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

/-- A packet can meet the unit window only if its centre is in this range. -/
def intersects (u : ℝ) (n : ℕ) : Prop :=
  ∃ r < size n, low n r ≤ u + 1 ∧ u ≤ high n r

def slice (T : ℝ) (n : ℕ) (t : ℝ) :=
  c n * ∑ r ∈ range (size n), ((if low n r ≤ exp T then wave (low n r) t else 0) -
                                (if high n r ≤ exp T then wave (high n r) t else 0))
def partialSum (T t : ℝ) := ∑ n ∈ range (⌊T⌋₊ + 1), slice T n t

/-- Quantitative divergence on the full time axis. The numerator on the left is T^(1/16). -/
theorem mean_rate :
    ∀ᶠ T : ℝ in atTop, √(√(√(√T))) / 128 ≤ (∫ t in (0:ℝ)..T, signal t ^ 2) / T := by
  sorry

/-- The Cesàro mean of the squared signal tends to positive infinity. -/
theorem mean_divergence :
    Tendsto (fun T : ℝ ↦ (∫ t in (0:ℝ)..T, signal t ^ 2) / T) atTop atTop := by
  sorry

/-- The individual cosine coefficients are square summable. -/
theorem coefficient_square_sum :
    Summable (fun n ↦ (size n : ℝ) * (c n ^ 2 + (-c n) ^ 2)) := by
  sorry

/-- The two ordered groups in each packet are disjoint and the packets are separated. -/
theorem frequency_order :
    (∀ n, StrictMono (low n) ∧ StrictMono (high n)) ∧
    (∀ n r s, r < size n → low n r < high n s) ∧
    (∀ m n r s, m < n → r < size m → high m r + 1 < low n s) := by
  sorry

/-- The series converges absolutely when grouped in packets. Its sum is continuous. -/
theorem packet_convergence : (∀ t, Summable (fun n ↦ packet n t)) ∧ Continuous signal := by
  sorry

/-- Even counting entire packets intersecting a unit window gives a logarithmic bound. -/
theorem log_local_count (u : ℝ) (s : Finset ℕ) (hs : ∀ i ∈ s, intersects u i) :
    (∑ i ∈ s, (2:ℝ) * size i) ≤ 2 * log (|u| + 1) := by
  sorry

/-- No frequency from a packet beyond the truncation range can meet the cutoff. -/
theorem cutoff_support (T : ℝ) (n : ℕ) (hn : ⌊T⌋₊ + 1 ≤ n) :
    ∀ r, exp T < low n r ∧ exp T < high n r := by
  sorry

/-- The exponential frequency cutoff approximates the signal uniformly up to time T. -/
theorem exponential_cutoff (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| ≤ T → |signal t - partialSum T t| < ε := by
  sorry

/-- Every bounded continuous approximant leaves a residual of divergent mean square. -/
theorem bounded_perturbation (g : ℝ → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ t, |g t| ≤ M) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0:ℝ)..T, (signal t - g t) ^ 2) / T) atTop atTop := by
  sorry

end Clustered
