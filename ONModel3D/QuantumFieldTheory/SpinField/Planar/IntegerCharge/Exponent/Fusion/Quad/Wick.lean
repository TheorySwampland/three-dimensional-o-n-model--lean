module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! Removing the first positive label gives the two Wick pairings.
Their four opposite-sign distances alone suffice for the bound on
the unit annulus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad

open Critical Scaling Scaling.Collision QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {x y u v : Point 2}

theorem wick (h : Data ν S z μ Δ α) (hc : Cross x y u v) :
    F ν z x y u v ≤ powerKernel Δ x u * powerKernel Δ y v +
      powerKernel Δ x v * powerKernel Δ y u := by
  have hf : F ν z x y u v ≤ Cloud.joint ν z [x,y] [u,v] := by
    unfold F
    split
    · exact Cloud.joint_nonneg h.toRegular h.grid hc.disjoint
    exact le_rfl
  refine hf.trans ((Cloud.joint_remove_power h.toInput h.grid h.unit hc.disjoint).trans_eq ?_)
  rw [← Cloud.joint_pair h.toInput h.grid h.unit hc.2.2.2,
    ← Cloud.joint_pair h.toInput h.grid h.unit hc.2.2.1]
  exact Fin.sum_univ_two (fun j => powerKernel Δ x ([u,v].get j) *
    Cloud.joint ν z [y] ([u,v].eraseIdx j.val))

theorem bounded (h : Data ν S z μ Δ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y u v : Point 2}, Span 1 x y u v → F ν z x y u v ≤ C := by
  let B := (1/2 : ℝ) ^ (-2*Δ)
  have hp : 0 < B := by unfold B; positivity
  have hb {a b : Point 2} (hs : Range 1 a b) : powerKernel Δ a b ≤ B :=
    Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/2) hs.1
      (by linarith only [h.lower])
  refine ⟨B*B + B*B, by positivity, fun {x y u v} hs => ?_⟩
  have hc := hs.cross zero_lt_one
  exact (wick h hc).trans (add_le_add
    (mul_le_mul (hb hs.1) (hb hs.2.2.2) (powerKernel_pos Δ hc.2.2.2).le hp.le)
    (mul_le_mul (hb hs.2.1) (hb hs.2.2.1) (powerKernel_pos Δ hc.2.2.1).le hp.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad
