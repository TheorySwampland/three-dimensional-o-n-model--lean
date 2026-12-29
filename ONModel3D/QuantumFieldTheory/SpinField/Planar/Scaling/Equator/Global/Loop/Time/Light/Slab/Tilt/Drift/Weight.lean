module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer

/-! # The bond product in a moving transverse coordinate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open StatisticalMechanics Cylinder Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator Matrix


open NonGaussian (betaChi)
open Angular (Bits canonical)

variable (n : ℕ) (m b : ℕ+)

def siteWeight (x east north future : Bits n) : ℝ :=
  (Fintype.card (Bits n) : ℝ)⁻¹ *
  (Kernel.bond betaChi (canonical n x) (canonical n east) *
   Kernel.bond betaChi (canonical n x) (canonical n north) *
   Kernel.bond betaChi (canonical n x) (canonical n future))

/-- The last bond includes one horizontal translation at every time step,
including the join of the last and first layers. -/
theorem drifting_path (L : ℕ+) (x : ZMod L.val → Flat.Layer n m b) :
    (∏ t, drifting n m b (x t) (x (t+1))) =
      ((∏ t, ∏ i : Flat.Section m b, siteWeight n (x t i) (x t (i+(1,0)))
         (x t (i+(0,1))) (x (t+1) (i+(1,0))) : ℝ) : ℂ) := by
  let _ : DecidableEq (Flat.Section m b) := fun _ _ => Classical.propDecidable _
  let h := fun t => spanWeight n m b (x t)
  let v := fun t => Kernel.vertical betaChi (canonical n) (x t) (drift n m b 1 (x (t+1)))
  let α := (Fintype.card (Bits n) : ℝ)⁻¹
  let c := (Fintype.card (Flat.Layer n m b) : ℝ)⁻¹
  have hc : c = ∏ _ : Flat.Section m b, α := by
    rw [Finset.prod_const,Finset.card_univ]
    dsimp only [c,Flat.Layer,α]
    rw [Fintype.card_fun,Nat.cast_pow,inv_pow]
  have he (t : ZMod L.val) : drifting n m b (x t) (x (t+1)) =
      ((c * (h t * v t * h (t+1)) : ℝ) : ℂ) := by
    change ((c * (h t * v t * spanWeight n m b (drift n m b 1 (x (t+1)))) : ℝ) : ℂ) = _
    rw [spanWeight_drift]
  have hshift : (∏ t : ZMod L.val, h (t+1)) = ∏ t, h t :=
    Equiv.prod_comp (Equiv.addRight (1:ZMod L.val)) h
  simp only [he,← Complex.ofReal_prod]
  apply congrArg Complex.ofReal
  calc
    _ = ∏ t, c * (h t * h t * v t) := by
      simp only [Finset.prod_mul_distrib,hshift]
      rw [mul_right_comm (∏ t, h t)]
    _ = _ := by
      refine Finset.prod_congr rfl fun t _ => ?_
      unfold h spanWeight
      rw [Cycle.half_mul_half,hc]
      simp only [v,Kernel.vertical,drift_apply,Int.cast_one,α,siteWeight,Finset.prod_mul_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
