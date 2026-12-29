module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Pairing

/-! Translate the larger pair away from the origin and move the whole
experiment out by four dyadic steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {Q : FieldLaw 2} {Δ d a : ℝ} {hQ : HasProducts Q}

open Pulse (centerPoint)
open QFTInfra.Foundation

def pullback (f : RealTest) : RealTest := SchwartzMap.compSubConstCLM ℝ (-centerPoint) f

def before (Y : Pulse) : Pulse := { Y with pair := (pullback Y.pair.1,pullback Y.pair.2) }

def magnify (Δ d : ℝ) (Y : Pulse) := (before Y).scale Δ (-d) ⟨16,by norm_num⟩

theorem slide_pullback (f : RealTest) : Pulse.slide (pullback f) = f := by
  apply SchwartzMap.ext
  intro x
  change f (x-centerPoint - -centerPoint) = f x
  rw [sub_neg_eq_add,sub_add_cancel]

theorem motion_before (hi : Invariant Q) (Y : Pulse) :
    motion hi ((before Y).value hQ) = Y.value hQ := by
  rw [← Pulse.translated_value]
  simp only [Pulse.translated,before,slide_pullback]

theorem mesh_four (n : ℕ) :
    Dilation.mesh (Pulse.mesh (n+4)) ⟨16,by norm_num⟩ = Pulse.mesh n := by
  apply Subtype.ext
  change (1/2:ℝ)^(n+4)*16 = (1/2:ℝ)^n
  rw [pow_add]
  ring

theorem magnify_chain (hs : Scales Q Δ) (X : Pulse) (d : ℝ) (n : ℕ) :
    action hs ⟨16,by norm_num⟩ ((X.chain Δ d (n+4)).value hQ) =
      (16:ℝ)^d • (X.chain Δ d n).value hQ := by
  rw [Pulse.chain,Pulse.chain,Pulse.scale_value _ _ _ _ _ hs,Pulse.scale_value _ _ _ _ _ hs,
    map_smul,Pulse.composition hs,mesh_four,smul_smul]
  refine congrArg (· • _) ?_
  rw [show (Pulse.mesh (n+4)).val = (Pulse.mesh n).val * (16:ℝ)⁻¹ by
    simp only [Pulse.mesh,pow_add]; ring,Real.mul_rpow (Pulse.mesh n).property.le (by positivity),
    Real.inv_rpow (by positivity),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 16),inv_inv,mul_comm]

theorem positioned (hs : Scales Q Δ) (hi : Invariant Q) (X Y : Pulse) (d : ℝ) (n : ℕ) :
    ⟪Y.value hQ,motion hi ((X.chain Δ d (n+4)).value hQ)⟫_ℝ =
      ⟪(X.chain Δ d n).value hQ,(magnify Δ d Y).value hQ⟫_ℝ := by
  rw [← motion_before (hQ := hQ) hi Y,LinearIsometry.inner_map_map,real_inner_comm,
    ← (action hs ⟨16,by norm_num⟩).inner_map_map,magnify_chain hs,
    magnify,Pulse.scale_value _ _ _ _ _ hs,real_inner_smul_left,real_inner_smul_right]
  rw [neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
