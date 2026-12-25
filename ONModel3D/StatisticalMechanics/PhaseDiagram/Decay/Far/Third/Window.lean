module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Scale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Table
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Result

/-! The estimates of one and two far windows against a box, arrival/remote.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter Finset MeasureTheory
open Duration (Window windowed two unit)
open Growth (envelope triple)
open Tensor (point)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- A nonnegative window in a shell of radius `S`. -/
structure IsRemote (a b : ℝ) (S : ℕ) (f : Window) : Prop where
  nonneg : 0 ≤ f
  nonzero : f ≠ 0
  support : ∀ y, f y ≠ 0 → a ≤ ‖point S y‖ ∧ ‖point S y‖ ≤ b

/-- The total weight of a window. -/
def total (f : Window) : ℝ := ∑ y ∈ f.support, f y

variable {a b : ℝ} {R S : ℕ} {f g : Window}

theorem IsRemote.inner (hf : IsRemote a b S f) (hS : 0 < S) {y : Site} (hy : y ∈ f.support) :
    a * S / 2 ≤ radius y := by
  have hS' : (0:ℝ) < S := Nat.cast_pos.mpr hS
  have h1 := (hf.support y (Finsupp.mem_support_iff.mp hy)).1
  have h2 := norm_point_le hS (x := y) (r := radius y)
    (QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.radius_le.mp le_rfl)
  have h3 := (le_div_iff₀ hS').mp (h1.trans h2)
  linarith

theorem IsRemote.apart (hf : IsRemote a b S f) (hS : 0 < S) (hR : 512 * (R:ℝ) ≤ a * S) {x y : Site}
    (hx : radius x ≤ 4 * R) (hy : y ∈ f.support) : a * S / 4 ≤ radius (y - x) := by
  have h1 := hf.inner hS hy
  have h2 := Growth.radius_triangle y x 0
  rw [sub_zero, sub_zero] at h2
  have h3 : (radius y : ℝ) ≤ radius (y - x) + 4 * R := by exact_mod_cast h2.trans (Nat.add_le_add_left hx _)
  have h4 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  linarith

theorem unit_sum (ht : IsTranslationInvariant ν) (z : Site) (f : Window) :
    two i j ν (unit z) f = ∑ y ∈ f.support, f y * charge i j 1 ν (y - z) := by
  rw [Ratio.two_sum ht, unit, Finsupp.support_single _ one_ne_zero, sum_singleton]
  exact sum_congr rfl fun y _ => by rw [Finsupp.single_eq_same, one_mul]

theorem near_sum (x z : Site) (f : Window) : windowed i j ν {unit x, unit x} {unit z, f} =
    ∑ y ∈ f.support, f y * triple i j ν x z y := by
  rw [Multiset.pair_comm (unit z), Multiset.insert_eq_cons f, Leg.windowed_negative]
  refine sum_congr rfl fun y _ => ?_
  change f y * windowed i j ν {unit x, unit x} {unit y, unit z} = _
  rw [Multiset.pair_comm (unit y), Leg.triple_unit]

theorem far_sum (x : Site) (f g : Window) : windowed i j ν {unit x, unit x} {f, g} =
    ∑ y ∈ f.support, ∑ y' ∈ g.support, f y * g y' * triple i j ν x y y' := by
  rw [Multiset.insert_eq_cons f, Leg.windowed_negative]
  refine sum_congr rfl fun y _ => ?_
  change f y * windowed i j ν {unit x, unit x} {unit y, g} = _
  rw [near_sum, mul_sum]
  exact sum_congr rfl fun y' _ => by ring

/-- The two-point function on the shell is at least of the order of the axial value. -/
theorem shell_lower (hn : Ratio.Far.Newtonian i j ν) (hpos : ∀ R, 0 < axial i j ν R) (ha : 0 < a)
    (hb : 0 < b) : ∀ᶠ S : ℕ in atTop, ∀ y : Site, a ≤ ‖point S y‖ → ‖point S y‖ ≤ b →
      axial i j ν S / (2 * b) ≤ charge i j 1 ν y := by
  filter_upwards [hn a b (1 / (2 * b)) ha (by positivity)] with S hS y h1 h2
  have h3 := (abs_le.mp (hS y h1 h2)).1
  have h4 : b⁻¹ ≤ ‖point S y‖⁻¹ := inv_anti₀ (ha.trans_le h1) h2
  have h5 : b⁻¹ = 1 / (2 * b) + 1 / (2 * b) := by field_simp; norm_num
  have h6 : 1 / (2 * b) ≤ charge i j 1 ν y / axial i j ν S := by linarith
  rw [le_div_iff₀ (hpos S)] at h6
  exact (le_of_eq (by ring)).trans h6

theorem IsRemote.total_pos (hf : IsRemote a b S f) : 0 < total f := by
  obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.mpr hf.nonzero
  exact sum_pos (fun y hy => lt_of_le_of_ne (hf.nonneg y) (Finsupp.mem_support_iff.mp hy).symm) ⟨y, hy⟩

/-- The response at the origin bounds the total weight. -/
theorem IsRemote.response (hf : IsRemote a b S f) (ht : IsTranslationInvariant ν) {c : ℝ}
    (hc : ∀ y : Site, a ≤ ‖point S y‖ → ‖point S y‖ ≤ b → c ≤ charge i j 1 ν y) :
    c * total f ≤ two i j ν (unit 0) f := by
  rw [unit_sum ht, total, mul_sum]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨h1, h2⟩ := hf.support y (Finsupp.mem_support_iff.mp hy)
  rw [sub_zero, mul_comm]
  exact mul_le_mul_of_nonneg_left (hc y h1 h2) (hf.nonneg y)

/-- A sum over a window with a uniform bound of the summand. -/
theorem IsRemote.sum_le (hf : IsRemote a b S f) {F : Site → ℝ} {T : ℝ}
    (hF : ∀ y ∈ f.support, F y ≤ T) : ∑ y ∈ f.support, f y * F y ≤ total f * T := by
  rw [total, sum_mul]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hF y hy) (hf.nonneg y)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
