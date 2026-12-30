module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Trace

/-! Relative entropy for a limit of bounded time-zero perturbations.
Both the moving vector and the final vector see the same limiting
reading, by the exponential bound for the reflected angular integral. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real Set
open Perturb (charge charge_tendsto relative_of_readings attainable_of_strong)
open Recovery.Strong.Magnetic (info info_le)
open Recovery.Plane (future space vacuum mirror_preserving)
open Dyson (sweep)
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : space Q →ₗᵢ[ℂ] H} {σ : ℝ} {x y : Lp ℝ 2 Q.toMeasure}

theorem expVector_tendsto {Y : ℕ → Lp ℝ 2 Q.toMeasure}
    (hσ : 0 < σ) (hY : ∀ n, Tame Q.toMeasure rate σ (Y n)) (hy : Tame Q.toMeasure rate σ y)
    (hlim : Tendsto Y atTop (𝓝 y)) (j : space Q →ₗᵢ[ℂ] H) :
    Tendsto (fun n => j (expVector ((hY n).exp_mem rate_pos hσ))) atTop
      (𝓝 (j (expVector (hy.exp_mem rate_pos hσ)))) := by
  have he := ((Dyson.realize j).continuous.tendsto _).comp (exponential_tendsto hσ hY hy hlim)
  rw [Dyson.realize_eq j (hy.exp_mem rate_pos hσ) (exponential_ae hσ hy)] at he
  exact he.congr fun n => Dyson.realize_eq j ((hY n).exp_mem rate_pos hσ)
    (exponential_ae hσ (hY n))

variable [CompleteSpace H] {M : VonNeumannAlgebra H} {Ω : H}
    {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΩ : j (vacuum Q) = Ω) (hangle : AngleReach j (standard h h') ht)

include ha hn hΩ hangle

theorem relative_trace {c : ℕ → ℝ} {X : ℕ → Field 2 → ℝ}
    (hX : ∀ n, TraceAction M j (c n) (X n))
    (hσ : 0 < σ) (hb : ∀ n, Tame Q.toMeasure rate σ (Dyson.reading (hX n)))
    (hx : Tendsto (fun n => Dyson.reading (hX n)) atTop (𝓝 x))
    (hs : sweep ht x = y) (he : MemLp (fun w => exp (y w)) 2 Q.toMeasure)
    (hz : j (expVector he) ≠ 0) :
    let ζ := j (expVector he)
    ∃ D : Lp ℝ 2 Q.toMeasure, ⇑D =ᵐ[Q.toMeasure] (fun w => exp (doubled (mirror_preserving hν hS hl) y w)) ∧
      IntegrableOn (integrand (score M (expect (NormedSpace.normalize ζ)) (expect Ω))) (Ioi 0) ∧
      relative M (expect (NormedSpace.normalize ζ)) (expect Ω) =
        2 * π * (⟪x,D⟫_ℝ / ‖ζ‖^2) - 2 * log ‖ζ‖ := by
  intro ζ
  let hm := mirror_preserving hν hS hl
  let Y := fun n => sweep ht (Dyson.reading (hX n))
  have htY : Tendsto Y atTop (𝓝 y) :=
    ((sweep_continuous ht).tendsto' x y hs).comp hx
  have hY (n : ℕ) : Tame Q.toMeasure rate (π*σ) (Y n) := tame_sweep ht (hb n)
  have hy : Tame Q.toMeasure rate (π*σ) y :=
    (tame_closed Q _).mem_of_tendsto htY (.of_forall hY)
  have hf : AEStronglyMeasurable[info future] (⇑y) Q.toMeasure :=
    (isClosed_aestronglyMeasurable (info_le future)).mem_of_tendsto htY
      (.of_forall fun n => sweep_future (hX n) ht)
  have hτ := mul_pos pi_pos hσ
  have hδ := mul_pos zero_lt_two hτ
  let D := exponential hδ (doubled_tame hm hy)
  have hd := exponential_tendsto hδ (fun n => doubled_tame hm (hY n)) (doubled_tame hm hy)
    (((doubled_continuous hm).tendsto y).comp htY)
  choose B hB hsa hbound hAct using fun n => (hX n).lower.operator
  have h₀ : ‖Ω‖ = 1 := by rw [← hΩ,j.norm_map,Recovery.Plane.norm_vacuum]
  refine ⟨D,exponential_ae _ _,relative_of_readings (h := h) (h' := h')
    (B := B) (b := (⟪Ω,Dyson.realize j x⟫_ℂ).re) h₀ hz ?_ (expVector_tendsto hτ hY hy htY j) ?_ ?_ ?_⟩
  · intro n
    obtain ⟨V,A,W,hT,hc,hV,hA⟩ := Dyson.bounded_twist (hX n) hΩ hangle
      ((hY n).exp_mem rate_pos hτ) (hB n) (hAct n)
    exact attainable_of_strong ζ hT hc hV hA
  · exact (hx.inner (𝕜 := ℝ) hd).congr fun n =>
      (Acts.on_exp (hX n) hν hS ha hl hn (hAct n) hτ (hY n) (sweep_future (hX n) ht)).symm
  · exact (hx.inner (𝕜 := ℝ) (tendsto_const_nhds (x := D))).congr fun n =>
      (Acts.on_exp (hX n) hν hS ha hl hn (hAct n) hτ hy hf).symm
  · refine charge_tendsto (B := B) (tendsto_const_nhds (x := Ω)) ?_
    exact (((Dyson.realize j).continuous.tendsto x).comp hx).congr fun n => by
      rw [Function.comp_apply,← hΩ,Acts.on_vacuum (hX n) (hAct n)]

theorem relative_ray {Z : ℕ → Lp ℝ 2 Q.toMeasure}
    (hZ : ∀ n, RayAction M j (Z n)) (hσ : 0 < σ)
    (hb : ∀ n, Tame Q.toMeasure rate σ (Z n)) (hx : Tendsto Z atTop (𝓝 x))
    (hs : sweep ht x = y) (T : ℝ)
    (he : MemLp (fun w => exp ((T • y : Lp ℝ 2 Q.toMeasure) w)) 2 Q.toMeasure)
    (hz : j (expVector he) ≠ 0) :
    let ζ := j (expVector he)
    ∃ D : Lp ℝ 2 Q.toMeasure, ⇑D =ᵐ[Q.toMeasure]
      (fun w => exp (doubled (mirror_preserving hν hS hl) (T • y) w)) ∧
      IntegrableOn (integrand (score M (expect (NormedSpace.normalize ζ)) (expect Ω))) (Ioi 0) ∧
      relative M (expect (NormedSpace.normalize ζ)) (expect Ω) =
        2 * π * (⟪T • x,D⟫_ℝ / ‖ζ‖^2) - 2 * log ‖ζ‖ := by
  obtain ⟨τ,c,X,hX,hτ,hX',hx'⟩ := trace_sequence hσ hb hx hZ T
  exact relative_trace hν hS ha hl hn hΩ hangle hX hτ hX' hx'
    ((sweep_smul ht T x).trans (congrArg (T • ·) hs)) he hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar
