module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Extent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Build
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Only a finite free-wall test of one clipped difference at a
time is used in the construction of the thermal tensor rule. The
test is at the actual temperature and the two adjacent report
indices are fixed before passage to the fine lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Contact (innerRadius)
open Gaussian.Transfer (cut Wall)
open scoped Topology

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)} {δ U η c C : ℝ}

def Walls (S : LatticeFamily) (K : Set (FieldLaw 2)) (δ U : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ Q ∈ K, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
    Realization S b a z Q → ∀ᶠ k in atTop, ∀ i t,
      Wall (b k) (cut (heightBound δ j)
        (d.column (b k) (a k) (j+1) i t - d.column (b k) (a k) j i t))
        (3+7*δ) U (d.extent (a k) j) (innerRadius (a k) 1)

theorem series_of_walls (hd : 0 < δ) (hd' : δ < 1) (hU : 1 ≤ U)
    (hw : d.Walls S K δ U) :
    ∃ (m : ℕ) (e : ℕ → ℝ), d.Series S K m e ∧ Summable e ∧ ∀ j, 0 ≤ e j := by
  obtain ⟨B,hB,h⟩ := Transfer.cutoff Current.bounded_twist hU hd hd'
  obtain ⟨p,hp,he⟩ := choose_power hd
  have hg := d.difference_moment (by omega : 1 ≤ 2*p) (by positivity : 0 < δ/8)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hw.and ((d.margin hd hd').and hg))
  refine ⟨m,_,?_,summable_error hd B,fun j =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (fraction_pos _).le _)⟩
  intro j hj Q hQ b a z hx
  obtain ⟨hw',hr,hg'⟩ := hm j hj
  have hM : 0 < heightBound δ j := Real.rpow_pos_of_pos (fraction_pos _) _
  filter_upwards [hw' Q hQ b a z hx,hr hx.fine,hg' hx.fine] with k hk ⟨h₁,h₂⟩ hc i t
  have h₃ := h (d.extent_one _ _) h₁
    ((d.column_continuous _ _ _ _ _).sub (d.column_continuous _ _ _ _ _))
    (d.pair_support _ _ _ _ _) hp hM (hc (b k) i t) (hk i t)
  exact h₃.trans ((add_le_add le_rfl (he j)).trans (place_bound hB h₂))

theorem construct_of_walls (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hK : K ⊆ family S)
    (F : ∀ Q, Q ∈ K → Entries) (hF : d.Observations S K F)
    (hd : 0 < δ) (hd' : δ < 1) (hU : 1 ≤ U) (hw : d.Walls S K δ U) :
    ∃ (D : ℝ) (f : Rule S K D), f.tensor = F ∧ f.Common ∧ f.Visible := by
  obtain ⟨_,_,hs,he,hn⟩ := d.series_of_walls hd hd' hU hw
  exact d.construct hS hg hη hc hC hK F hF hs he hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
