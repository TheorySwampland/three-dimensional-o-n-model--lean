module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Parameter
import Mathlib.Tactic

/-! The lifted coordinates of an original site. Their moduli may
shrink slightly but the phase is kept for both layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate

open MeasureTheory Finset
open Four.Normal (radial)
open scoped ENNReal

open Four.Stream (Graph Profile Positive Center Branch)

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {X : Finset V} {Y : Finset E} {s L : ℝ} {p : Profile N V E}

omit [DecidableEq V] [DecidableEq E] in
theorem norm_A (G : Graph N V E) (σ : V → Spin N) (i : V) (l : Bool) :
    ‖G.A σ i l‖ ≤ 1 := by
  cases l
  · exact Trace.norm_coord_le G.axes.cd _
  exact Trace.norm_coord_le G.axes.ab _

theorem origin_eq (G : Graph N V E) (s L : ℝ) (Y : Finset E) (p : Profile N V E)
    {i : V} (hi : i ∉ X) :
    (change G s L X Y p).1.1 i = p.1.1 i := by
  simp only [origin, Raise.patch, ite_eq_right hi]

theorem A_eq (G : Graph N V E) (s L : ℝ) (Y : Finset E) (p : Profile N V E)
    {i : V} (hi : i ∉ X) (l : Bool) :
    G.A (change G s L X Y p).1.1 i l = G.A p.1.1 i l := by
  simp only [Stream.Graph.A, origin_eq G s L Y p hi]

theorem origin_arg (G : Graph N V E) (s : ℝ) (hL : 4 ≤ L) (X : Finset V)
    (Y : Finset E) (p : Profile N V E) (i : V) (l : Bool) :
    Complex.arg (G.A (change G s L X Y p).1.1 i l) = Complex.arg (G.A p.1.1 i l) := by
  by_cases hi : i ∈ X
  · obtain ⟨hρ, hρ'⟩ := lift_range hL
    simp only [Stream.Graph.A, origin, Raise.patch, ite_eq_left hi]
    cases l
    · exact Raise.arg_second G.axes hρ hρ' _
    exact Raise.arg_first G.axes hρ hρ' _
  rw [A_eq G s L Y p hi]

private theorem origin_bounds (G : Graph N V E) (s : ℝ) (hL : 4 ≤ L)
    (Y : Finset E) (p : Profile N V E) {i : V} (hi : i ∈ X) (l : Bool) :
    let a := ‖G.A p.1.1 i l‖
    let a' := ‖G.A (change G s L X Y p).1.1 i l‖
    Real.sqrt (L⁻¹ ^ 6 / 2) ≤ a' ∧
      Real.sqrt (1 - L⁻¹ ^ 6) * a ≤ a' ∧ a' ^ 2 ≤ a ^ 2 + L⁻¹ ^ 6 / 2 := by
  obtain ⟨hρ, hρ'⟩ := lift_range hL
  simp only [Stream.Graph.A, origin, Raise.patch, ite_eq_left hi]
  cases l
  · exact Raise.second_bounds G.axes hρ hρ' _
  exact Raise.first_bounds G.axes hρ hρ' _

theorem origin_le (G : Graph N V E) (s : ℝ) (hL : 4 ≤ L) (Y : Finset E)
    (p : Profile N V E) {i : V} (hi : i ∈ X) (l : Bool) :
    L⁻¹ ^ 4 ≤ ‖G.A (change G s L X Y p).1.1 i l‖ :=
  (lift_floor hL).trans (origin_bounds G s hL Y p hi l).1

theorem origin_lower (G : Graph N V E) (s : ℝ) (hL : 4 ≤ L) (X : Finset V) (Y : Finset E)
    (p : Profile N V E) (i : V) (l : Bool) :
    (1 - L⁻¹ ^ 6) * ‖G.A p.1.1 i l‖ ≤ ‖G.A (change G s L X Y p).1.1 i l‖ := by
  by_cases hi : i ∈ X
  · exact (mul_le_mul_of_nonneg_right (lift_factor hL) (norm_nonneg _)).trans
      (origin_bounds G s hL Y p hi l).2.1
  rw [A_eq G s L Y p hi]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (lift_range hL).1.le)

theorem origin_upper (G : Graph N V E) (s : ℝ) (hL : 4 ≤ L) (X : Finset V) (Y : Finset E)
    (p : Profile N V E) (i : V) (l : Bool) :
    ‖G.A (change G s L X Y p).1.1 i l‖ ^ 2 ≤ ‖G.A p.1.1 i l‖ ^ 2 + L⁻¹ ^ 6 / 2 := by
  by_cases hi : i ∈ X
  · exact (origin_bounds G s hL Y p hi l).2.2
  rw [A_eq G s L Y p hi]
  exact le_add_of_nonneg_right (half_pos (lift_range hL).1).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate
end
