module

public import Mathlib

/-!
# A clustered cosine expansion with divergent mean square

A variant of the construction in Section 6 of Ranbaixin's squarefree
mean-square manuscript (commit 5fb2a0d). All claims concern one explicit
real signal. No hypothesis on zeta zeros or prime number error terms
enters this file.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Finset
open scoped Interval

namespace Clustered

/-- The scale of packet n. -/
def x (n : ℕ) : ℝ := n + 1
def size (n : ℕ) : ℕ := (n+1)^2
def center (n : ℕ) := exp (x n ^ 2) + 4 * x n ^ 4
def amp (n : ℕ) := 1 / √(√(x n))
def c (n : ℕ) := amp n / x n ^ 2
def gap (n : ℕ) := 1 / x n ^ 4
def low (n r : ℕ) := center n + (r : ℝ) / x n ^ 12
def high (n r : ℕ) := low n r + gap n
def wave (b t : ℝ) := cos (b * t)
def packet (n : ℕ) (t : ℝ) :=
  c n * ∑ r ∈ range (size n), (wave (low n r) t - wave (high n r) t)
def signal (t : ℝ) := ∑' n : ℕ, packet n t
def weight (n : ℕ) := 1 / x n ^ 2

private theorem x_ge (n : ℕ) : 1 ≤ x n := le_add_of_nonneg_left (Nat.cast_nonneg n)
private theorem xp (n : ℕ) : 0 < x n := lt_of_lt_of_le zero_lt_one (x_ge n)
private theorem cast_size (n : ℕ) : (size n : ℝ) = x n ^ 2 := by simp [size, x]
private theorem ap (n : ℕ) : 0 < amp n := by unfold amp; have := xp n; positivity
private theorem cp (n : ℕ) : 0 < c n := div_pos (ap n) (pow_pos (xp n) 2)
private theorem gp (n : ℕ) : 0 < gap n := div_pos zero_lt_one (pow_pos (xp n) 4)
private theorem wp (n : ℕ) : 0 < weight n := div_pos zero_lt_one (pow_pos (xp n) 2)
private theorem ac (n : ℕ) : c n * (size n : ℝ) = amp n :=
  (cast_size n).symm ▸ div_mul_cancel₀ (amp n) (pow_pos (xp n) 2).ne'
private theorem sw : Summable weight := by
  simpa [show weight = fun n ↦ 1 / x n ^ 2 from rfl, x] using (summable_nat_add_iff 1).mpr
    ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))

private theorem amp_le (n : ℕ) : amp n ≤ 1 :=
  (div_le_one (sqrt_pos.mpr (sqrt_pos.mpr (xp n)))).mpr
    (one_le_sqrt.mpr (one_le_sqrt.mpr (x_ge n)))

private theorem gap_le (n : ℕ) : gap n ≤ weight n :=
  one_div_le_one_div_of_le (pow_pos (xp n) 2) (pow_le_pow_right₀ (x_ge n) (by decide : 2 ≤ 4))
private theorem w_le (n : ℕ) : weight n ≤ 1 :=
  (div_le_one (pow_pos (xp n) 2)).mpr (one_le_pow₀ (x_ge n))

private theorem cw (b : ℝ) : Continuous (wave b) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

private theorem iw (b T : ℝ) : IntervalIntegrable (wave b) volume 0 T :=
  (cw b).intervalIntegrable 0 T

private theorem wab (b t : ℝ) : |wave b t| ≤ 1 := Real.abs_cos_le_one _

private def proj (f : ℝ → ℝ) (b T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, f t * wave b t

private def kern (a T : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, wave a t

private theorem twice (a b T : ℝ) :
    2 * proj (wave a) b T = kern (a - b) T + kern (a + b) T := by
  rw [proj, kern, kern, ← intervalIntegral.integral_add (iw _ _) (iw _ _),
    ← intervalIntegral.integral_const_mul]

  exact intervalIntegral.integral_congr fun t _ ↦ by
    simp only [wave, sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    ring

private theorem kern_upper {a d : ℝ} (T : ℝ) (hd : 0 < d) (h : d ≤ |a|) :
    |kern a T| ≤ 1 / d := by
  have ha := abs_pos.mp (hd.trans_le h)
  simp only [kern, wave, intervalIntegral.integral_comp_mul_left _ ha, integral_cos, mul_zero,
    Real.sin_zero, sub_zero, smul_eq_mul, abs_mul, abs_inv]
  simpa only [one_div, mul_one] using mul_le_mul (inv_anti₀ hd h) (Real.abs_sin_le_one (a*T))
    (abs_nonneg _) (inv_nonneg.mpr hd.le)

private theorem kern_lower {a T : ℝ} (ht : 0 ≤ T) (ha : 0 ≤ a) (haT : a * T ≤ 1 / 4) :
    3 * T / 4 ≤ kern a T := by
  have val (t : ℝ) (h : t ∈ Set.Icc 0 T) : (3/4 : ℝ) ≤ wave a t := by
    have hi := Real.abs_cos_sub_cos_le (a*t) 0
    rw [sub_zero, Real.cos_zero, abs_of_nonneg (mul_nonneg ha h.1)] at hi
    unfold wave
    linarith [(abs_le.mp hi).1, mul_le_mul_of_nonneg_left h.2 ha]
  have key := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (c := (3/4 : ℝ))) (iw a T) val
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at key
  unfold kern
  linarith

private theorem proj_far {a b d : ℝ} (T : ℝ) (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdiff : d ≤ |a-b|) : |proj (wave a) b T| ≤ 1 / d := by
  have hsum : d ≤ |a + b| := hdiff.trans ((abs_sub_le_iff.mpr
    ⟨by linarith, by linarith⟩ : |a-b| ≤ a + b).trans (le_abs_self _))
  exact abs_le.mpr (by
    constructor <;> linarith [(abs_le.mp (kern_upper T hd hdiff)).1, (abs_le.mp (kern_upper T hd hsum)).1,
      (abs_le.mp (kern_upper T hd hdiff)).2, (abs_le.mp (kern_upper T hd hsum)).2, twice a b T])

private theorem center_ge (n : ℕ) : x n ^ 2 ≤ center n := by
  unfold center
  linarith [Real.add_one_le_exp (x n ^ 2), pow_nonneg (xp n).le 4]

private theorem center_one (n : ℕ) : 1 ≤ center n :=
  (one_le_pow₀ (x_ge n)).trans (center_ge n)

private theorem sep {m n : ℕ} (hmn : m < n) :
    center m + x m ^ 2 + x n ^ 2 + 2 ≤ center n := by
  have h : x m + 1 ≤ x n := by
    unfold x
    linarith [show (m : ℝ) + 1 ≤ n by exact_mod_cast hmn]
  have h' : x m ^ 2 + 1 ≤ x n ^ 2 := by
    nlinarith [x_ge m]
  have he := Real.exp_le_exp.mpr (show x m ^ 2 ≤ x n ^ 2 by linarith)
  unfold center
  nlinarith [one_le_pow₀ (n := 2) (x_ge n), sq_nonneg (x m),
    mul_le_mul_of_nonneg_right h' (show 0 ≤ x m ^ 2 + x n ^ 2 by positivity)]

private theorem low_ge (n r : ℕ) : center n ≤ low n r :=
  le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (xp _).le _))

private theorem index_le {n r : ℕ} (hr : r ∈ range (size n)) : (r : ℝ) < x n ^ 2 := by
  rw [← cast_size]
  exact_mod_cast mem_range.mp hr

private theorem low_le {n r : ℕ} (hr : r ∈ range (size n)) :
    low n r - center n < gap n := by
  rw [low, add_sub_cancel_left, gap, div_lt_div_iff₀ (pow_pos (xp _) _) (pow_pos (xp _) _)]
  calc
    _ < x n ^ 2 * x n ^ 4 := mul_lt_mul_of_pos_right (index_le hr) (pow_pos (xp _) _)
    _ ≤ _ := by rw [← pow_add, one_mul]; exact pow_le_pow_right₀ (x_ge n) (by decide)

private theorem high_le {n r : ℕ} (hr : r ∈ range (size n)) : high n r ≤ center n + 2 := by
  unfold high
  linarith [low_le hr, gap_le n, w_le n]

private theorem wave_sep {m n : ℕ} (hmn : m ≠ n) {a : ℝ} (lo : center m ≤ a)
    (hi : a ≤ center m + 2) (T : ℝ) :
    |proj (wave a) (center n) T| ≤ weight m := by
  have hdiff : x m ^ 2 ≤ |a - center n| := by
    rcases lt_or_gt_of_ne hmn with h | h
    · rw [abs_sub_comm]
      exact le_trans (by linarith [sep h, sq_nonneg (x n)]) (le_abs_self _)
    · exact le_trans (by linarith [sep h, sq_nonneg (x n)]) (le_abs_self _)
  exact proj_far T (pow_pos (xp m) _) (le_trans zero_le_one ((center_one _).trans lo))
    (le_trans zero_le_one (center_one _)) hdiff

private theorem low_short {n r : ℕ} (hr : r ∈ range (size n)) {T : ℝ}
    (ht : 0 ≤ T) (hu : 4 * T ≤ x n ^ 10) :
    (low n r - center n) * T ≤ 1 / 4 := by
  rw [low, add_sub_cancel_left, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos (xp _) _) (by norm_num)]
  calc
    _ = ↑r * (4 * T) := by ring
    _ ≤ x n ^ 2 * x n ^ 10 :=
      mul_le_mul (index_le hr).le hu (by positivity) (sq_nonneg _)
    _ = _ := by ring

private theorem inside {n r : ℕ} (hr : r ∈ range (size n)) {T : ℝ}
    (ht : 64 * x n ^ 4 ≤ T) (hu : 4 * T ≤ x n ^ 10) :
    T / 4 ≤ proj (wave (low n r)) (center n) T - proj (wave (high n r)) (center n) T := by
  have h4 : 1 ≤ x n ^ 4 := one_le_pow₀ (x_ge n)
  have hl : 0 ≤ low n r := zero_le_one.trans ((center_one _).trans (low_ge n r))
  have hz : 0 ≤ T := by linarith
  have hp := kern_lower hz (sub_nonneg.mpr (low_ge n r)) (low_short hr hz hu)
  have hq := kern_upper (a := low n r + center n) T (zero_lt_one : (0:ℝ) < 1)
    ((show 1 ≤ low n r + center n by linarith [center_one n]).trans (le_abs_self _))
  have hrp := proj_far (a := high n r) (b := center n) T (gp n)
    (add_nonneg hl (gp n).le) (zero_le_one.trans (center_one _))
    ((show gap n ≤ high n r - center n by unfold high; linarith [low_ge n r]).trans (le_abs_self _))
  rw [gap, one_div_one_div] at hrp
  linarith [twice (low n r) (center n) T, (abs_le.mp hq).1, (abs_le.mp hrp).2]

private theorem pc (n : ℕ) : Continuous (packet n) := by
  unfold packet wave
  fun_prop

private theorem packet_proj (m n : ℕ) (T : ℝ) :
    proj (packet m) (center n) T = c m * ∑ r ∈ range (size m),
      (proj (wave (low m r)) (center n) T - proj (wave (high m r)) (center n) T) := by
  have h (r : ℕ) : IntervalIntegrable
      (fun t ↦ wave (low m r) t * wave (center n) t - wave (high m r) t * wave (center n) t)
        volume 0 T :=
    (((cw _).mul (cw _)).sub ((cw _).mul (cw _))).intervalIntegrable 0 T
  simp only [proj, packet, mul_assoc, Finset.sum_mul, sub_mul]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun i _ ↦ h i)]
  exact congrArg (c m * ·) (sum_congr rfl fun i _ ↦ intervalIntegral.integral_sub
    (((cw (low m i)).mul (cw (center n))).intervalIntegrable 0 T)
    (((cw (high m i)).mul (cw (center n))).intervalIntegrable 0 T))

private theorem self_proj {n : ℕ} {T : ℝ} (ht : 64 * x n ^ 4 ≤ T) (hu : 4 * T ≤ x n ^ 10) :
    amp n * (T/4) ≤ proj (packet n) (center n) T := by
  rw [packet_proj, ← ac n, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using
    (Finset.sum_le_sum (s := range (size n)) (fun _ hr ↦ inside hr ht hu))) (cp _).le

private theorem av_bound {n : ℕ} {B : ℝ} {f : ℕ → ℝ}
    (h : ∀ r ∈ range (size n), |f r| ≤ B) :
    |c n * ∑ r ∈ range (size n), f r| ≤ amp n * B := by
  rw [abs_mul, abs_of_pos (cp n), ← ac n, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (by simpa using Finset.sum_le_sum h)) (cp n).le

private theorem far_proj {m n : ℕ} (hmn : m ≠ n) (T : ℝ) :
    |proj (packet m) (center n) T| ≤ 2 * weight m := by
  rw [packet_proj]
  calc
    _ ≤ amp m * (2 * weight m) := by
      apply av_bound
      intro r hr
      have hlo := low_ge m r
      have hhi : low m r ≤ high m r := le_add_of_nonneg_right (gp m).le
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (wave_sep hmn hlo (hhi.trans (high_le hr)) T)
        (wave_sep hmn (hlo.trans hhi) (high_le hr) T))
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (by norm_num) (wp m).le) (amp_le m)

private theorem pk_small (n : ℕ) (t : ℝ) : |packet n t| ≤ |t| * gap n := by
  calc
    _ ≤ amp n * (|t| * gap n) := by
      apply av_bound
      intro r _
      refine (Real.abs_cos_sub_cos_le _ _).trans ?_
      rw [← sub_mul, high, sub_add_cancel_left, abs_mul, abs_neg, abs_of_pos (gp _), mul_comm]
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (gp n).le) (amp_le n)

private theorem pk_bd (n : ℕ) (t : ℝ) : ‖packet n t‖ ≤ |t| * weight n :=
  (Real.norm_eq_abs _).trans_le ((pk_small _ _).trans
    (mul_le_mul_of_nonneg_left (gap_le n) (abs_nonneg _)))

private theorem sum_packet (t : ℝ) : Summable (fun n ↦ packet n t) :=
  Summable.of_norm_bounded (sw.mul_left |t|) (fun n ↦ pk_bd n t)

private theorem cont_signal {T : ℝ} (ht : 0 ≤ T) :
    ContinuousOn signal (Set.uIcc 0 T) := by
  rw [Set.uIcc_of_le ht]
  exact continuousOn_tsum (fun i ↦ (pc i).continuousOn) (sw.mul_left T)
    (fun i t ht ↦ (pk_bd i t).trans
      (mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg ht.1]; exact ht.2) (wp i).le))

private theorem hs_proj (b : ℝ) {T : ℝ} (ht : 0 ≤ T) :
    HasSum (fun i ↦ proj (packet i) b T) (proj signal b T) := by
  simp only [proj, intervalIntegral.integral_of_le ht]
  refine hasSum_integral_of_dominated_convergence
    (F := fun i t ↦ packet i t * wave b t) (fun i _ ↦ T * weight i)
    (fun i ↦ ((pc i).mul (cw _)).aestronglyMeasurable)
    (fun i ↦ ?_) (ae_of_all _ fun _ ↦ sw.mul_left T) (integrable_const _) ?_

  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    rw [norm_mul, Real.norm_eq_abs (wave _ _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (wab b t)).trans ((pk_bd i t).trans
      (mul_le_mul_of_nonneg_right (by rw [abs_of_pos h.1]; exact h.2) (wp i).le))
  · exact ae_of_all _ fun t ↦ (sum_packet t).hasSum.mul_right _

private def budget : ℝ := ∑' n, (2:ℝ) * weight n
private theorem weight_sum : HasSum (fun n ↦ 2 * weight n) budget := (sw.mul_left 2).hasSum

private theorem proj_bound {n : ℕ} {T : ℝ} (ht : 0 ≤ T) :
    proj (packet n) (center n) T - budget ≤ proj signal (center n) T := by
  refine hasSum_le (fun m ↦ ?_) ((hasSum_ite_eq n _).sub weight_sum) (hs_proj (center n) ht)
  by_cases h : m = n
  · subst m
    simp [show 0 ≤ weight n from (wp n).le]
  · simpa [h] using (abs_le.mp (far_proj h T)).1

private def test (s : Finset ℕ) (t : ℝ) := ∑ n ∈ s, wave (center n) t
private theorem ctest (s : Finset ℕ) : Continuous (test s) :=
  continuous_finsetSum s (fun n _ ↦ cw (center n))

private theorem diag_wave (b : ℝ) {T : ℝ} (ht : 0 ≤ T) :
    proj (wave b) b T ≤ T := by
  have k (t : ℝ) : wave b t * wave b t ≤ 1 :=
    (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (wab _ _)).trans (wab _ _))
  have h := intervalIntegral.integral_mono (μ := volume) ht (((cw b).mul (cw b)).intervalIntegrable 0 T)
    (intervalIntegrable_const (c := (1:ℝ))) k
  simpa [proj, smul_eq_mul] using h

private theorem test_proj {s : Finset ℕ} {n : ℕ} (hn : n ∈ s) {T : ℝ}
    (ht : 0 ≤ T) (hc : (s.card : ℝ) ≤ T) : proj (test s) (center n) T ≤ 2*T := by
  have h (m : ℕ) : proj (wave (center m)) (center n) T ≤ (if m = n then T else 0) + 1 := by
    by_cases hm : m = n
    · simp only [hm, ite_true]
      exact (diag_wave _ ht).trans (le_add_of_nonneg_right zero_le_one)
    · simpa [hm] using
        ((le_of_abs_le (wave_sep hm le_rfl (le_add_of_nonneg_right (by norm_num)) T)).trans (w_le m))
  have hi : proj (test s) (center n) T = ∑ m ∈ s, proj (wave (center m)) (center n) T := by
    simp only [proj, test, Finset.sum_mul]
    exact intervalIntegral.integral_finsetSum
      (fun i _ ↦ ((cw (center i)).mul (cw (center n))).intervalIntegrable 0 T)
  rw [hi]
  refine (Finset.sum_le_sum (fun m _ ↦ h m)).trans ?_
  simp only [sum_add_distrib, sum_ite_eq', hn, ite_true, sum_const, nsmul_eq_mul, mul_one]
  linarith

private theorem proj_sum {T : ℝ} (s : Finset ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc 0 T)) :
    (∫ t in (0:ℝ)..T, f t * test s t) = ∑ n ∈ s, proj f (center n) T := by
  simp only [proj, test, Finset.mul_sum]
  exact intervalIntegral.integral_finsetSum
    (fun i _ ↦ (hf.mul (cw (center i)).continuousOn).intervalIntegrable)

private theorem energy {s : Finset ℕ} {T b : ℝ} (ht : 0 < T)
    (hc : (s.card : ℝ) ≤ T) (hb : 0 < b) (he : budget ≤ b * T)
    (h : ∀ n ∈ s, 16*b ≤ amp n ∧ 64 * x n ^ 4 ≤ T ∧ 4*T ≤ x n ^ 10) :
    4 * b ^ 2 * s.card ≤ (∫ t in (0:ℝ)..T, signal t ^ 2) / T := by
  have hp (n : ℕ) (hn : n ∈ s) : 3 * b * T ≤ proj signal (center n) T := by
    obtain ⟨h1,h2,h3⟩ := h n hn
    linarith [mul_le_mul_of_nonneg_right h1 ht.le, self_proj h2 h3, proj_bound (n := n) ht.le]
  have h1 : (s.card : ℝ) * (3 * b * T) ≤ ∫ t in (0:ℝ)..T, signal t * test s t := by
    rw [proj_sum s (cont_signal ht.le)]
    simpa using Finset.sum_le_sum hp
  have h2 : (∫ t in (0:ℝ)..T, test s t * test s t) ≤ (s.card : ℝ) * (2 * T) := by
    rw [proj_sum s (ctest s).continuousOn]
    simpa using Finset.sum_le_sum (s := s) (fun i hi ↦ test_proj hi ht.le hc)
  have key (t : ℝ) : 2*b * (signal t * test s t) - b^2 * (test s t * test s t) ≤ signal t ^ 2 :=
    by linarith [sq_nonneg (signal t - b * test s t)]
  have hs := cont_signal ht.le
  have hc' := (ctest s).continuousOn (s := Set.uIcc 0 T)
  have hl : IntervalIntegrable (fun t ↦ 2*b * (signal t * test s t)) volume 0 T :=
    (hs.mul hc').intervalIntegrable.const_mul _
  have hr : IntervalIntegrable (fun t ↦ b^2 * (test s t * test s t)) volume 0 T :=
    (hc'.mul hc').intervalIntegrable.const_mul _
  have hh := intervalIntegral.integral_mono ht.le (hl.sub hr) ((hs.pow 2).intervalIntegrable) key
  rw [intervalIntegral.integral_sub hl hr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hh
  simp only [Pi.pow_apply] at hh
  apply (le_div_iff₀ ht).mpr
  linarith only [hh, mul_le_mul_of_nonneg_left h1 hb.le, mul_le_mul_of_nonneg_left h2 (sq_nonneg b)]

private theorem sqrt_le {a : ℝ} (ha : 1 ≤ a) : √a ≤ a :=
  Real.sqrt_le_iff.mpr ⟨zero_le_one.trans ha, by nlinarith⟩

private theorem band {N : ℕ} {T : ℝ} (HN : 64 ≤ (N : ℝ)) (hb : budget ≤ N)
    (hT : (N:ℝ)^8 ≤ T) (hu : T ≤ (2*(N:ℝ))^8) :
    √(2*(N:ℝ)) / 128 ≤ (∫ t in (0:ℝ)..T, signal t ^ 2) / T := by
  have hn : (1:ℝ) ≤ N := by linarith
  have hn' : (0:ℝ) < N := by linarith
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  let b : ℝ := 1 / (16 * √(√(2*(N:ℝ))))
  have bp : 0 < b := by unfold b; positivity
  have hh : 1 ≤ 2 * (N:ℝ) := by linarith
  have t32 : 32 * (N:ℝ)^2 ≤ T := by
    have h3 := pow_le_pow_right₀ hn (by decide : 3 ≤ 8)
    linarith [mul_le_mul_of_nonneg_right HN (sq_nonneg (N:ℝ)), sq_nonneg (N:ℝ)]
  have he : budget ≤ b * T := by
    refine hb.trans ?_
    rw [show b = _ from rfl, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    have hsq := (sqrt_le (one_le_sqrt.mpr hh)).trans (sqrt_le hh)
    linarith [mul_le_mul_of_nonneg_left hsq hn'.le]
  let s := Ico N (2*N)
  have hc : (s.card : ℝ) = N := by simp [s, Nat.card_Ico, two_mul]
  have hcT : (s.card : ℝ) ≤ T := by
    rw [hc]
    exact le_trans (le_self_pow₀ hn (by decide : (8:ℕ) ≠ 0)) hT
  have h (n : ℕ) (hnm : n ∈ s) : 16*b ≤ amp n ∧ 64 * x n ^ 4 ≤ T ∧ 4*T ≤ x n ^ 10 := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hnm
    have lo' : (N : ℝ) ≤ x n := by unfold x; linarith [show (N:ℝ) ≤ n by exact_mod_cast lo]
    have hi' : x n ≤ 2 * (N:ℝ) := by unfold x; exact_mod_cast hi
    refine ⟨?_,?_,?_⟩

    · rw [show 16*b = (1:ℝ) / √(√(2*(N:ℝ))) by unfold b; field_simp]
      exact one_div_le_one_div_of_le (sqrt_pos.mpr (sqrt_pos.mpr (xp n)))
        (sqrt_le_sqrt (sqrt_le_sqrt hi'))
    · have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) HN 4
      linarith only [hT, pow_le_pow_left₀ (xp n).le hi' 4,
        mul_le_mul_of_nonneg_right h4 (show 0 ≤ (N:ℝ)^4 by positivity), show 0 ≤ (N:ℝ)^4 by positivity]
    · have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) HN 2
      linarith only [hu, pow_le_pow_left₀ hn'.le lo' 10,
        mul_le_mul_of_nonneg_right h2 (show 0 ≤ (N:ℝ)^8 by positivity), show 0 ≤ (N:ℝ)^8 by positivity]
  refine le_trans ?_ (energy ht hcT bp he h)
  rw [hc]
  unfold b
  rw [div_pow, mul_pow, sq_sqrt (sqrt_nonneg _)]
  field_simp
  rw [sq_sqrt (by positivity)]
  linarith

private def root (t : ℝ) := √(√(√t))

private theorem root_pow {t : ℝ} (ht : 0 ≤ t) : root t ^ 8 = t := by
  rw [root, show 8 = 2*2*2 from rfl, pow_mul, pow_mul, sq_sqrt (sqrt_nonneg _),
    sq_sqrt (sqrt_nonneg _), sq_sqrt ht]

/-- Quantitative divergence on the full time axis. The numerator on the left is T^(1/16). -/
theorem mean_rate :
    ∀ᶠ T : ℝ in atTop, √(√(√(√T))) / 128 ≤ (∫ t in (0:ℝ)..T, signal t ^ 2) / T := by
  have hr : Tendsto root atTop atTop := tendsto_sqrt_atTop.comp
    (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop)
  have hn : Tendsto (fun t : ℝ ↦ (⌊root t⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp hr)
  filter_upwards [hn.eventually (eventually_ge_atTop 64),
    hn.eventually (eventually_ge_atTop budget), eventually_ge_atTop (0:ℝ)] with t h1 h2 ht
  have h3 : root t ≤ 2 * (⌊root t⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (root t)]
  refine le_trans (div_le_div_of_nonneg_right (sqrt_le_sqrt h3) (by norm_num)) (band h1 h2 ?_ ?_)
  · exact (pow_le_pow_left₀ (by positivity) (Nat.floor_le (show 0 ≤ root t from sqrt_nonneg _)) 8).trans_eq
      (root_pow ht)
  · exact (root_pow ht).symm.trans_le (pow_le_pow_left₀ (sqrt_nonneg _) h3 8)

/-- The Cesàro mean of the squared signal tends to positive infinity. -/
theorem mean_divergence :
    Tendsto (fun T : ℝ ↦ (∫ t in (0:ℝ)..T, signal t ^ 2) / T) atTop atTop := by
  have h := tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  exact tendsto_atTop_mono' atTop mean_rate ((h.comp h).atTop_div_const (by norm_num))

/-- The individual cosine coefficients are square summable. -/
theorem coefficient_square_sum :
    Summable (fun n ↦ (size n : ℝ) * (c n ^ 2 + (-c n) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) weight_sum.summable
  have h := xp i
  have h1 : amp i ^ 2 ≤ 1 := by nlinarith [ap i, amp_le i]
  rw [cast_size, neg_sq, c, weight]
  field_simp
  linarith

/-- The two ordered groups in each packet are disjoint and the packets are separated. -/
theorem frequency_order :
    (∀ n, StrictMono (low n) ∧ StrictMono (high n)) ∧
    (∀ n r s, r < size n → low n r < high n s) ∧
    (∀ m n r s, m < n → r < size m → high m r + 1 < low n s) := by
  have hl (n : ℕ) : StrictMono (low n) := fun _ _ hij ↦
    add_lt_add_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (pow_pos (xp n) _)) _
  refine ⟨fun n ↦ ⟨hl n, fun i j hij ↦ add_lt_add_left (hl n hij) _⟩, ?_, ?_⟩
  · intro n r s hr
    unfold high
    linarith [low_le (mem_range.mpr hr), low_ge n s]
  · intro m n r s hm hr
    linarith [sep hm, low_ge n s, high_le (mem_range.mpr hr),
      one_le_pow₀ (x_ge n) (n := 2), one_le_pow₀ (x_ge m) (n := 2)]

/-- The series converges absolutely when grouped in packets. Its sum is continuous. -/
theorem packet_convergence : (∀ t, Summable (fun n ↦ packet n t)) ∧ Continuous signal := by
  refine ⟨sum_packet, continuous_iff_continuousAt.mpr fun t ↦ ?_⟩
  have h : ContinuousOn signal (Set.Icc (-(|t|+1)) (|t|+1)) := by
    refine continuousOn_tsum (fun i ↦ (pc i).continuousOn) (sw.mul_left (|t|+1))
      (fun i y hy ↦ (pk_bd i y).trans ?_)
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hy) (wp i).le
  exact h.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))

/-- A packet can meet the unit window only if its centre is in this range. -/
def intersects (u : ℝ) (n : ℕ) : Prop :=
  ∃ r < size n, low n r ≤ u + 1 ∧ u ≤ high n r

private theorem unique_hit {u : ℝ} {i j : ℕ} (hi : intersects u i) (hj : intersects u j) : i = j := by
  obtain ⟨r,hr,hir,hri⟩ := hi
  obtain ⟨s,hs,hjs,hsj⟩ := hj
  exact le_antisymm (le_of_not_gt (fun h ↦ by linarith [frequency_order.2.2 j i s r h hs]))
    (le_of_not_gt (fun h ↦ by linarith [frequency_order.2.2 i j r s h hr]))

/-- Even counting entire packets intersecting a unit window gives a logarithmic bound. -/
theorem log_local_count (u : ℝ) (s : Finset ℕ) (hs : ∀ i ∈ s, intersects u i) :
    (∑ i ∈ s, (2:ℝ) * size i) ≤ 2 * log (|u| + 1) := by
  by_cases he : s.Nonempty
  · obtain ⟨n,hn⟩ := he
    have hsingle : s = {n} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hn, fun i hi ↦ unique_hit (hs i hi) (hs n hn)⟩
    obtain ⟨r,_,hr,_⟩ := hs n hn
    rw [hsingle, sum_singleton, cast_size]
    refine mul_le_mul_of_nonneg_left ((le_log_iff_exp_le (by positivity)).mpr ?_) (by norm_num)
    have h := low_ge n r
    unfold center at h
    linarith [le_abs_self u, pow_nonneg (xp n).le 4]
  · rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_left (abs_nonneg _)))

def slice (T : ℝ) (n : ℕ) (t : ℝ) :=
  c n * ∑ r ∈ range (size n), ((if low n r ≤ exp T then wave (low n r) t else 0) -
                                (if high n r ≤ exp T then wave (high n r) t else 0))
def partialSum (T t : ℝ) := ∑ n ∈ range (⌊T⌋₊ + 1), slice T n t

private theorem upper_center (n : ℕ) : center n ≤ exp (5 * x n ^ 2) := by
  have hh : 0 ≤ x n ^ 2 := sq_nonneg _
  have he : 1 + x n ^ 2 ≤ exp (x n ^ 2) := by linarith [Real.add_one_le_exp (x n ^ 2)]
  have h3 : 1 + 4 * x n ^ 2 ≤ exp (4 * x n ^ 2) := by linarith [Real.add_one_le_exp (4*x n ^ 2)]
  unfold center
  rw [show 5 * x n ^ 2 = x n ^ 2 + 4 * x n ^ 2 by ring, Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left h3 (exp_pos (x n ^ 2)).le,
    mul_le_mul_of_nonneg_right he hh]

private theorem missing {T : ℝ} {n : ℕ} (h : exp T < center n) (t : ℝ) :
    slice T n t = 0 := by
  unfold slice
  refine mul_eq_zero_of_right _ (sum_eq_zero fun r _ ↦ ?_)
  have h1 : exp T < low n r := h.trans_le (low_ge n r)
  have h2 : exp T < high n r := h1.trans_le (le_add_of_nonneg_right (gp n).le)
  simp only [ite_eq_right h1.not_ge, ite_eq_right h2.not_ge, sub_zero]

/-- No frequency from a packet beyond the truncation range can meet the cutoff. -/
theorem cutoff_support (T : ℝ) (n : ℕ) (hn : ⌊T⌋₊ + 1 ≤ n) :
    ∀ r, exp T < low n r ∧ exp T < high n r := by
  have h : T < x n := by
    unfold x
    linarith [Nat.lt_floor_add_one T, show (⌊T⌋₊:ℝ) + 1 ≤ n from by exact_mod_cast hn]
  have h1 : exp T < center n := (Real.exp_lt_exp.mpr
    (h.trans_le (le_self_pow₀ (x_ge n) (by decide : (2:ℕ) ≠ 0)))).trans_le
      (le_add_of_nonneg_right (by have := xp n; positivity))
  exact fun r ↦ ⟨h1.trans_le (low_ge n r), (h1.trans_le (low_ge n r)).trans_le
    (le_add_of_nonneg_right (gp n).le)⟩

private theorem outside (T t : ℝ) (n : ℕ) (hn : n ∉ range (⌊T⌋₊ + 1)) :
    slice T n t = 0 := by
  simp only [slice, ite_eq_right (cutoff_support T n (le_of_not_gt (mt mem_range.mpr hn)) _).1.not_ge,
    ite_eq_right (cutoff_support T n (le_of_not_gt (mt mem_range.mpr hn)) _).2.not_ge,
    sub_zero, sum_const_zero, mul_zero]

private theorem full {T : ℝ} {n : ℕ} (h : center n + 2 ≤ exp T) (t : ℝ) :
    packet n t - slice T n t = 0 := by
  apply sub_eq_zero.mpr
  refine congrArg (c n * ·) (sum_congr rfl fun r hr ↦ ?_)
  have h1 := (high_le hr).trans h
  have h2 : low n r ≤ exp T := (le_add_of_nonneg_right (gp n).le).trans h1
  simp only [ite_eq_left h1, ite_eq_left h2]

private theorem slice_error (T t : ℝ) (n : ℕ) :
    |packet n t - slice T n t| ≤ 4 * amp n := by
  have h (a : ℝ) : |if a ≤ exp T then wave a t else 0| ≤ 1 := by
    split
    · exact wab _ _
    · norm_num
  have l : |packet n t| ≤ amp n * 2 := av_bound (fun r _ ↦ (abs_sub _ _).trans
    (by simpa [one_add_one_eq_two] using add_le_add (wab (low n r) t) (wab (high n r) t)))
  have r : |slice T n t| ≤ amp n * 2 := av_bound (fun r _ ↦ (abs_sub _ _).trans
    (by simpa [one_add_one_eq_two] using add_le_add (h (low n r)) (h (high n r))))
  linarith [abs_sub (packet n t) (slice T n t)]

private theorem at_most_one (T : ℝ) (N : ℕ) :
    ∃ q : ℕ, ∀ k : ℕ, center (k+N) ≤ exp T → exp T < center (k+N) + 2 → k = q := by
  by_cases h : ∃ q, center (q+N) ≤ exp T ∧ exp T < center (q+N) + 2
  · obtain ⟨q,h1,h2⟩ := h
    refine ⟨q, fun k hk hk' ↦ ?_⟩
    rcases lt_trichotomy (k+N) (q+N) with he|he|he
    · linarith [sep he, sq_nonneg (x (k+N)), sq_nonneg (x (q+N))]
    · exact Nat.add_right_cancel he
    · linarith [sep he, sq_nonneg (x (k+N)), sq_nonneg (x (q+N))]
  · exact ⟨0, fun k h1 h2 ↦ (h ⟨k,h1,h2⟩).elim⟩

private theorem missing_bd {T t : ℝ} {n : ℕ} (h : exp T < center n) (ht : |t| ≤ T) :
    |packet n t - slice T n t| ≤ 5 * weight n := by
  rw [missing h, sub_zero]
  have h1 : T ≤ 5 * x n ^ 2 := (Real.exp_lt_exp.mp (h.trans_le (upper_center _))).le
  refine (pk_small _ _).trans ((mul_le_mul_of_nonneg_right (ht.trans h1) (gp n).le).trans ?_)
  have hn := xp n
  rw [gap, weight]
  field_simp
  exact le_rfl

private theorem lim_amp : Tendsto amp atTop (𝓝 0) := by
  have hx : Tendsto x atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  simpa [show amp = fun i ↦ 1 / √(√(x i)) from rfl, one_div, Pi.inv_def, Function.comp_def] using
    (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp hx)).inv_tendsto_atTop

private theorem err_sum {T t : ℝ} {N : ℕ} (h : ∀ n ∈ range N, center n + 2 ≤ exp T) :
    HasSum (fun k ↦ packet (k+N) t - slice T (k+N) t) (signal t - partialSum T t) := by
  have hs : Summable (fun n ↦ slice T n t) := summable_of_ne_finset_zero (outside T t)
  have he := (sum_packet t).sub hs
  refine ((summable_nat_add_iff N).mpr he).hasSum_iff.mpr ?_
  have eq := he.sum_add_tsum_nat_add N
  rw [Finset.sum_eq_zero (fun i hi ↦ full (h i hi) t), zero_add, (sum_packet t).tsum_sub hs,
    tsum_eq_sum (outside T t)] at eq
  exact eq

/-- The exponential frequency cutoff approximates the signal uniformly up to time T. -/
theorem exponential_cutoff (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| ≤ T → |signal t - partialSum T t| < ε := by
  have he2 : 0 < ε/2 := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp (lim_amp.eventually (gt_mem_nhds (by positivity : 0 < ε/8)))
  obtain ⟨N,hN,hN'⟩ := ((eventually_ge_atTop M).and
    ((tendsto_sum_nat_add (fun n ↦ 5 * weight n)).eventually (gt_mem_nhds he2))).exists
  have hfull : ∀ᶠ T : ℝ in atTop, ∀ i ∈ range N, center i + 2 ≤ exp T :=
    (eventually_all_finset _).mpr fun i _ ↦ tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hfull] with T hT
  intro t ht
  obtain ⟨q,hq⟩ := at_most_one T N
  let b := fun k ↦ 5 * weight (k+N) + if k = q then ε/2 else 0
  have hb : HasSum b ((∑' k, 5 * weight (k+N)) + ε/2) :=
    ((summable_nat_add_iff N).mpr (sw.mul_left 5)).hasSum.add (hasSum_ite_eq q _)
  have h (k : ℕ) : |packet (k+N) t - slice T (k+N) t| ≤ b k := by
    have hpos : 0 ≤ 5 * weight (k+N) := mul_nonneg (by norm_num) (wp _).le
    have hp : 0 ≤ if k = q then ε/2 else 0 := by split <;> positivity
    by_cases hn : center (k+N) ≤ exp T
    · by_cases hh : center (k+N) + 2 ≤ exp T
      · rw [full hh t, abs_zero]
        exact add_nonneg hpos hp
      · have he := hM (k+N) (hN.trans (Nat.le_add_left _ _))
        unfold b
        rw [ite_eq_left (hq k hn (lt_of_not_ge hh))]
        exact (slice_error T t (k+N)).trans (by linarith)
    · exact (missing_bd (lt_of_not_ge hn) ht).trans (le_add_of_nonneg_right hp)
  have hs := err_sum (t := t) hT
  have hbound := abs_le.mpr
    ⟨hasSum_le (fun k ↦ (abs_le.mp (h k)).1) hb.neg hs,
     hasSum_le (fun k ↦ (abs_le.mp (h k)).2) hs hb⟩
  exact hbound.trans_lt (by linarith)

/-- Every bounded continuous approximant leaves a residual of divergent mean square. -/
theorem bounded_perturbation (g : ℝ → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ t, |g t| ≤ M) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0:ℝ)..T, (signal t - g t) ^ 2) / T) atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),
    mean_divergence.eventually (eventually_ge_atTop (2 * (b + M^2)))] with T hT hh
  have hs : Continuous signal := packet_convergence.2
  have h (t : ℝ) : signal t ^ 2 - 2*M^2 ≤ 2*(signal t - g t)^2 := by
    have le := (abs_le.mp (hM t))
    nlinarith [sq_nonneg (signal t - 2 * g t), mul_nonneg
      (sub_nonneg.mpr le.2) (by linarith [le.1] : 0 ≤ M + g t)]
  have hl : IntervalIntegrable (fun t ↦ signal t ^ 2) volume 0 T := (hs.pow 2).intervalIntegrable _ _
  have hr : IntervalIntegrable (fun t ↦ 2 * (signal t - g t)^2) volume 0 T :=
    (((hs.sub hg).pow 2).intervalIntegrable _ _).const_mul _
  have hi := intervalIntegral.integral_mono hT.le (hl.sub intervalIntegrable_const) hr h
  rw [intervalIntegral.integral_sub hl intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul] at hi
  apply (le_div_iff₀ hT).mpr
  linarith only [hi, (le_div_iff₀ hT).mp hh]

end Clustered
