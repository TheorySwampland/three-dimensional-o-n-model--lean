module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Tangent.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Tangent.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Tangent.Product

/-! The modular derivative reads the two time-zero factors with opposite signs. -/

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

open Critical MeasureTheory
open Recovery.Plane (space vacuum project)
open Polar
open Dyson (sweep realize realize_eq)

variable {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {c σ τ : ℝ} {X : Field 2 → ℝ}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {x y z : Lp ℝ 2 Q.toMeasure}

local notation "S₀" => standard h h'

def opposite (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (x : Lp ℝ 2 Q.toMeasure) :=
  Lp.compMeasurePreserving _ (ht Real.pi) x

theorem opposite_tame (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hx : Tame Q.toMeasure rate σ x) : Tame Q.toMeasure rate σ (opposite ht x) :=
  (hx.comp (ht Real.pi)).congr (Lp.coeFn_compMeasurePreserving x _).symm

def weighted (hx : Tame Q.toMeasure rate σ x) (hy : Tame Q.toMeasure rate τ y)
    (hs : 0 < σ) (ht : 0 < τ) : Lp ℝ 2 Q.toMeasure :=
  (product_mem hx hy hs ht).toLp _

theorem weighted_ae (hx : Tame Q.toMeasure rate σ x) (hy : Tame Q.toMeasure rate τ y)
    (hs : 0 < σ) (ht : 0 < τ) :
    ⇑(weighted hx hy hs ht) =ᵐ[Q.toMeasure] fun w => x w * Real.exp (y w) :=
  (product_mem hx hy hs ht).coeFn_toLp

omit [CompleteSpace H] in
theorem weighted_action (hx : Tame Q.toMeasure rate σ x) (hy : Tame Q.toMeasure rate τ y)
    (hs : 0 < σ) (ht : 0 < τ) {B : H →L[ℂ] H} (b : Acts j X B)
    (he : ⇑x =ᵐ[Q.toMeasure] X) :
    B (j (expVector (hy.exp_mem rate_pos ht))) = Dyson.realize j (weighted hx hy hs ht) := by
  rw [realize_eq j (product_mem hx hy hs ht) (weighted_ae hx hy hs ht)]
  refine b _ _ ?_
  filter_upwards [lift_ae (product_mem hx hy hs ht),lift_ae (hy.exp_mem rate_pos ht),he]
    with w h₁ h₂ h₃
  rw [h₁,h₂,h₃,Complex.ofReal_mul]

theorem boundary (b : TraceAction M j c X) (hΩ : j (vacuum Q) = Ω)
    (ha : AngleReach j S₀ ht) (hs : 0 < σ)
    (hx : Tame Q.toMeasure rate σ (Dyson.reading b)) :
    let hy := tame_sweep ht hx
    let hu := mul_pos Real.pi_pos hs
    let ξ := j (expVector (hy.exp_mem rate_pos hu))
    HasDerivAt (fun t => motion S₀ t ξ)
      (I • Dyson.realize j (weighted hx hy hs hu - weighted (opposite_tame ht hx) hy hs hu)) 0 := by
  intro hy hu ξ
  obtain ⟨B,hB,hsB,-,hb⟩ := b.lower.operator
  obtain ⟨C,hC,-,-,hc⟩ := b.upper.operator
  obtain ⟨V,A,W,hT,hd,hv,hw⟩ := Dyson.bounded_twist b hΩ ha (hy.exp_mem rate_pos hu) hB hb
  obtain ⟨hf,hh⟩ := bounded hT hd hv hw
  have he := reflect hB hsB hC (edge b hΩ ha hb hc)
  have he' : (modularConjugation S₀).act (B ξ) = C ξ := by
    rw [← he,Conjugation.push_apply,hf]
  have hl : ⇑(opposite ht (Dyson.reading b)) =ᵐ[Q.toMeasure] X ∘ tiltField Real.pi :=
    (Lp.coeFn_compMeasurePreserving _ (ht _)).trans
      ((ht _).quasiMeasurePreserving.ae_eq_comp (Dyson.reading_ae b))
  rw [map_sub,← weighted_action hx hy hs hu hb (Dyson.reading_ae b),
    ← weighted_action (opposite_tame ht hx) hy hs hu hc hl,← he']
  exact hh

theorem sequence {c : ℕ → ℝ} {Z : ℕ → Field 2 → ℝ}
    (hZ : ∀ n, TraceAction M j (c n) (Z n)) (hΩ : j (vacuum Q) = Ω)
    (ha : AngleReach j S₀ ht) (hs : 0 < σ)
    (hb : ∀ n, Tame Q.toMeasure rate σ (Dyson.reading (hZ n)))
    (p : Tendsto (fun n => Dyson.reading (hZ n)) atTop (𝓝 x)) :
    let hx : Tame Q.toMeasure rate σ x := (tame_closed Q _).mem_of_tendsto p (.of_forall hb)
    let hy := tame_sweep ht hx
    let hu := mul_pos Real.pi_pos hs
    let ξ := j (expVector (hy.exp_mem rate_pos hu))
    HasDerivAt (fun t => motion S₀ t ξ)
      (I • Dyson.realize j (weighted hx hy hs hu - weighted (opposite_tame ht hx) hy hs hu)) 0 := by
  intro hx hy hu ξ
  have ho : Tendsto (fun n => opposite ht (Dyson.reading (hZ n))) atTop (𝓝 (opposite ht x)) :=
    (Lp.isometry_compMeasurePreserving (ht Real.pi)).continuous.continuousAt.tendsto.comp p
  have hq := ((sweep_continuous ht).tendsto _).comp p
  have hY (n : ℕ) := tame_sweep ht (hb n)
  have hw := (weighted_tendsto hb hY hs hu p hq).sub
    (weighted_tendsto (fun n => opposite_tame ht (hb n)) hY hs hu ho hq)
  exact closed (expVector_tendsto hu hY hy hq j)
    ((((Dyson.realize j).continuous.tendsto _).comp hw).const_smul I)
    (fun n => boundary (hZ n) hΩ ha hs (hb n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Tangent
end
