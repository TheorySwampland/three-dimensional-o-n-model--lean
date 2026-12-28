module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Dipole

/-! The same pulse on successive dyadic shells determines
an exact single-step dilation equation in the magnetic law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

def mesh (m : ℕ) : Spacing := ⟨(1/2:ℝ)^m,pow_pos (by norm_num) _⟩

def chain (X : Pulse) (Δ d : ℝ) (m : ℕ) := X.scale Δ d (mesh m)

theorem mesh_tendsto : Tendsto (fun m => (mesh m).val) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

variable (X : Pulse) (hQ : HasProducts Q) {Δ : ℝ} (hs : Scales Q Δ) (d : ℝ)

theorem shrinks (hx : X.supported a) (ha : 0 < a) : Shrinks (X.chain Δ d) := by
  intro δ hδ
  have hl := mesh_tendsto.mul_const a
  rw [zero_mul] at hl
  filter_upwards [hl.eventually_lt_const hδ] with m hm
  exact ⟨_,mul_pos (mesh m).property ha,hm,X.scale_support Δ d (mesh m) hx⟩

include hs in
theorem composition (v : Magnetic Q) (a b : Spacing) :
    action hs a (action hs b v) = action hs (Dilation.mesh b a) v := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (action hs b v) (preserves hs a)).trans ?_
  refine ((preserves hs a).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving v (preserves hs b))).trans ?_
  refine EventuallyEq.trans ?_
    (Lp.coeFn_compMeasurePreserving v (preserves hs (Dilation.mesh b a))).symm
  exact Eventually.of_forall fun ω => congrArg v (field_mul Δ b a ω).symm

theorem double (m : ℕ) : Dilation.mesh (mesh (m+1)) ⟨2,zero_lt_two⟩ = mesh m := by
  apply Subtype.ext
  change (1/2:ℝ)^(m+1) * 2 = (1/2:ℝ)^m
  rw [pow_succ]
  ring

theorem next (m : ℕ) :
    (X.chain Δ d m).value hQ = ((1/2:ℝ)^d) • action hs ⟨2,zero_lt_two⟩
      ((X.chain Δ d (m+1)).value hQ) := by
  rw [chain,chain,scale_value X hQ Δ d (mesh m) hs,scale_value X hQ Δ d (mesh (m+1)) hs,
    map_smul,composition hs,double,smul_smul]
  refine congrArg (· • action hs (mesh m) (X.value hQ)) ?_
  change ((1/2:ℝ)^m)^(-d) = (1/2:ℝ)^d * ((1/2:ℝ)^(m+1))^(-d)
  rw [pow_succ',Real.mul_rpow (by norm_num) (by positivity),← mul_assoc,
    ← Real.rpow_add (by norm_num : (0:ℝ)<1/2),add_neg_cancel,Real.rpow_zero,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse
end
