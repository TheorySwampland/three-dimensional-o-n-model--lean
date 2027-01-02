module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Swap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Polarize two positive packets. Only the two reflected diagonal values at time zero enter the bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal)
open Multiple.Expansion.Window
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror
  coordinateFieldMirror_reflect_apply coordinateFieldMirror_reflect_isometry IsUnitBumpAt)
open Filter MeasureTheory Finset
open scoped RealInnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}
    (hr : RepresentsCompactMoments Q K)
    (hs : ∀ n c, ContinuousOn (K n c) {x | Function.Injective x})

variable (hm : Collision.HasProducts Q) (hp : PlanePositive Q)
    (hk : Conformal K Δ) (u v : Packet)

include hr hs hm hp hk

theorem polarize :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z : ℂ | 0 < z.re} ∧
      (∀ t : ℝ, 0 ≤ t → G t = (read K u v t : ℂ)) ∧
      ∀ z : ℂ, 0 < z.re → ‖G z‖ ≤ (read K u u 0 + read K v v 0)/2 := by
  obtain ⟨F,hF,h₁,bF⟩ := table hr hs hm hp hk ![u,v] ![1,1]
  obtain ⟨H,hH,h₂,bH⟩ := table hr hs hm hp hk ![u,v] ![1,-1]
  refine ⟨fun z => (F z - H z)/4,(hF.sub hH).div_const _,?_,?_⟩
  · intro t ht
    dsimp only
    rw [h₁ _ ht,h₂ _ ht]
    simp only [quadratic,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      symmetric hr hs hk u v ht]
    push_cast
    ring
  intro z hz
  have h := (norm_sub_le (F z) (H z)).trans (add_le_add (bF z hz) (bH z hz))
  rw [norm_div]
  norm_num [quadratic,Fin.sum_univ_two] at h ⊢
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
