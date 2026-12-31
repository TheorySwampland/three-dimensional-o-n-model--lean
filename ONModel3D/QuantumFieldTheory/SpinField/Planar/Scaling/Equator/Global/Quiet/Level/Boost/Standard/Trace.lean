module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Standard.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Relative

/-! The unbounded ray limit preserves cyclicity of the normalized vacuum perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Standard

open Complex Filter Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Perturb
open scoped Topology ComplexConjugate InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}

open Critical MeasureTheory Real
open Planar.Recovery.Plane (space)
open Polar (expVector_tendsto sweep_continuous tame_sweep tame_closed trace_sequence sweep_smul)
open Dyson (sweep)
open NormedSpace (normalize)

variable {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {σ : ℝ} {x y : Lp ℝ 2 Q.toMeasure}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    (hΩ : j (Planar.Recovery.Plane.vacuum Q) = Ω) (ha : AngleReach j (standard h h') ht)
include hΩ ha

theorem trace {c : ℕ → ℝ} {X : ℕ → Field 2 → ℝ}
    (hX : ∀ n, TraceAction M j (c n) (X n))
    (hσ : 0 < σ) (hb : ∀ n, Tame Q.toMeasure rate σ (Dyson.reading (hX n)))
    (hx : Tendsto (fun n => Dyson.reading (hX n)) atTop (𝓝 x))
    (hs : sweep ht x = y) (he : MemLp (fun w => Real.exp (y w)) 2 Q.toMeasure)
    (hz : j (expVector he) ≠ 0) :
    Cyclic M (normalize (j (expVector he))) := by
  let ζ := j (expVector he)
  let Y := fun n => sweep ht (Dyson.reading (hX n))
  have htY : Tendsto Y atTop (𝓝 y) := ((sweep_continuous ht).tendsto' x y hs).comp hx
  have hY (n : ℕ) : Tame Q.toMeasure rate (π*σ) (Y n) := tame_sweep ht (hb n)
  have hy : Tame Q.toMeasure rate (π*σ) y :=
    (tame_closed Q _).mem_of_tendsto htY (.of_forall hY)
  have hτ := mul_pos pi_pos hσ
  choose B hB hsa hbound hAct using fun n => (hX n).lower.operator
  have h₀ : ‖Ω‖ = 1 := by rw [← hΩ,j.norm_map,Planar.Recovery.Plane.norm_vacuum]
  refine joint (h := h) (h' := h') (B := B) (b := (⟪Ω,Dyson.realize j x⟫_ℂ).re)
    h₀ hz ?_ (expVector_tendsto hτ hY hy htY j) ?_
  · intro n
    obtain ⟨V,A,W,hT,hc,hV,hA⟩ := Dyson.bounded_twist (hX n) hΩ ha
      ((hY n).exp_mem rate_pos hτ) (hB n) (hAct n)
    exact attainable_of_strong ζ hT hc hV hA
  refine charge_tendsto (B := B) (tendsto_const_nhds (x := Ω)) ?_
  exact (((Dyson.realize j).continuous.tendsto x).comp hx).congr fun n => by
    rw [Function.comp_apply,← hΩ,Polar.Acts.on_vacuum (hX n) (hAct n)]

theorem ray {Z : ℕ → Lp ℝ 2 Q.toMeasure}
    (hZ : ∀ n, RayAction M j (Z n)) (hσ : 0 < σ)
    (hb : ∀ n, Tame Q.toMeasure rate σ (Z n)) (hx : Tendsto Z atTop (𝓝 x))
    (hs : sweep ht x = y) (T : ℝ)
    (he : MemLp (fun w => Real.exp ((T • y : Lp ℝ 2 Q.toMeasure) w)) 2 Q.toMeasure)
    (hz : j (expVector he) ≠ 0) :
    Cyclic M (normalize (j (expVector he))) := by
  obtain ⟨τ,c,X,hX,hτ,hX',hx'⟩ := trace_sequence hσ hb hx hZ T
  exact trace hΩ ha hX hτ hX' hx' ((sweep_smul ht T x).trans (congrArg (T • ·) hs)) he hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Standard
end
