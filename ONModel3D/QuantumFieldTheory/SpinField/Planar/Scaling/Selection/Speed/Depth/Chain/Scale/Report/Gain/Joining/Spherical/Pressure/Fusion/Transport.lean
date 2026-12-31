module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Expense

/-! Convert the corrected child activity bound into the first
connected-family estimate on the parent scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion

open Reference Finset Translation.Vacuum
open Real (exp)
open scoped Classical

variable {I X : Type} {G : Gas I} {S : Finset I}
    {U : I → Finset X} {N : X → Finset X}
    {d rank : I → ℕ} {a : I → ℂ} {B : ℝ}

variable {Y : Type} {p : X → Y} {W : I → ℝ} {C D : ℝ}

theorem budget (h : Local G S U N d B a) (hr : Set.InjOn rank ↑S)
    (hw : ∀ i, 0 ≤ W i) (hc : ∀ x, ∑ i ∈ S with x ∈ U i, W i * exp (2*(d i:ℝ)) ≤ C)
    (R : ℝ) (hR : 0 ≤ R)
    (hp : ∀ y, ∃ t : Finset X, (∀ x, p x = y → x ∈ t) ∧ t.card * (R*(C+4*B)) ≤ D)
    {F : Gas (Atom I)} {M : Y → Finset Y}
    (hf : ∀ i ∈ atoms G S, ∀ j ∈ atoms G S, F.clash i j →
      ∃ x ∈ projected U p i, ∃ y ∈ M x, y ∈ projected U p j)
    (hn : ∀ x, (M x).card * D ≤ 1) (hd : 0 ≤ D) (hd' : D ≤ 1) :
    Budget F (atoms G S) (projected U p) (degree d) (fun i => R * weight G rank a W i) D := by
  refine rooted (fun i => mul_nonneg hR (weight_nonneg hw i)) hd hd' ?_ hf hn ?_
  · refine parent_charge (fun i => mul_nonneg (mul_nonneg hR (weight_nonneg hw i))
      (Real.exp_pos _).le) ?_ hp
    intro x
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (charge h hr hc x) hR)
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => mul_assoc _ _ _)
  exact fun i hi => card_image_le.trans (region_size h.size i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
