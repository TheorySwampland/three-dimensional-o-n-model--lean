module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Charge
public import UniqueCFT.Conformal.Modular.Tomita
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Cross
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Smooth

/-! At half a turn the commutant multiplier is the modular reflection of the initial multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Tangent

open Complex Filter Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Perturb
open scoped Topology ComplexConjugate InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}


local notation "𝕁" => modularConjugation (standard h h')
local notation "S₀" => standard h h'

theorem modular (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    {B : H →L[ℂ] H} (hb : B ∈ M) (hs : IsSelfAdjoint B) :
    Reach (fun t => unitary (standard h h') t) (B Ω)
      ((modularConjugation (standard h h')).act (B Ω)) Real.pi := by
  obtain ⟨V,hV,hb'⟩ := orbit_approx h h' hb hs
  refine Reach.closed (U := fun t => (unitary (standard h h') t).toLinearIsometry)
    Real.pi_pos (hb' Ω) (((modularConjugation (standard h h')).act.continuous.tendsto _).comp
    (hb' Ω)) (fun n => ?_)
  have ho := (hV n).1
  obtain ⟨C,_,hc⟩ := ho.bounded
  refine ⟨fun z => V n z Ω,(ho.entire.clm_apply (differentiable_const Ω)).differentiableOn,
    (ho.entire.clm_apply (differentiable_const Ω)).continuous.continuousOn,
    ⟨C*‖Ω‖,fun z hz hz' => (V n z).le_of_opNorm_le (hc z ⟨hz,hz'⟩) _⟩,ho.real_vacuum,?_⟩
  intro t
  change V n (t+Real.pi*I) Ω = unitary (standard h h') t
    ((modularConjugation (standard h h')).act (V n 0 Ω))
  have hv := (unitary (standard h h') t).symm_apply_eq.mpr (unitary_vacuum h h' t).symm
  rw [add_comm,ho.move,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,hv,half_push ho,
    (hV n).2.2.star_eq,Conjugation.push_apply,modularConjugation_vacuum h h']

theorem reflect {B C : H →L[ℂ] H} (hb : B ∈ M) (hs : IsSelfAdjoint B)
    (hc : C ∈ M.commutant) (hr : Reach (fun t => unitary S₀ t) (B Ω) (C Ω) Real.pi) :
    (𝕁).push B = C := by
  have hh : (𝕁).push B ∈ M.commutant := by
    rw [← conjugation_image h h']
    exact Conjugation.push_mem_image _ hb
  refine unique_vacuum (M := M.commutant) (by rwa [VonNeumannAlgebra.commutant_commutant])
    hh hc ?_
  obtain ⟨F,hd,hc',hp,h₀,h₁⟩ := modular h h' hb hs
  have he := Reach.value (U := fun t => (unitary S₀ t).toLinearIsometry)
    hd hc' hp h₀ hr Real.pi_pos le_rfl 0
  simp only [h₁,unitary_zero] at he
  rw [Conjugation.push_apply,modularConjugation_vacuum h h']
  exact he

open Critical MeasureTheory Real
open Recovery.Plane (space vacuum)
open Polar (Acts)

variable {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {c : ℝ} {X : Field 2 → ℝ}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

theorem edge (b : TraceAction M j c X) (hΩ : j (vacuum Q) = Ω)
    (ha : AngleReach j S₀ ht) {B C : H →L[ℂ] H}
    (hb : Acts j X B) (hc : Acts j (X ∘ tiltField π) C) :
    Reach (fun t => unitary S₀ t) (B Ω) (C Ω) π := by
  let Y (_ : Unit) := X
  have p : ∀ i, TraceAction M j c (Y i) := fun _ => b
  have hl : Ordered [(0,())] := by simp [Ordered,Real.pi_pos.le]
  have hu : Ordered (shift π [(0,())]) := by simp [shift,Ordered,Real.pi_pos.le]
  have he := (traceWords (c := fun _ : Unit => c) p hΩ ha).reach _ _ pi_pos hl hu
  have l : B Ω = traceWord (c := fun _ : Unit => c) p [(0,())] := by
    rw [← (traceWord_nil p).trans hΩ]
    refine hb _ _ ?_
    filter_upwards [lift_ae (angleProduct_mem p [(0,())]),lift_ae (angleProduct_mem p [])]
      with w h₁ h₂
    rw [h₁,h₂,angleProduct_cons,tiltField_zero,Complex.ofReal_mul]
  have u : C Ω = traceWord (c := fun _ : Unit => c) p (shift π [(0,())]) := by
    rw [← (traceWord_nil p).trans hΩ]
    simp only [shift,List.map_cons,List.map_nil,zero_add]
    refine hc _ _ ?_
    filter_upwards [lift_ae (angleProduct_mem p [(π,())]),lift_ae (angleProduct_mem p [])]
      with w h₁ h₂
    rw [h₁,h₂,angleProduct_cons,Complex.ofReal_mul]
    rfl
  rw [l,u]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Tangent
end
