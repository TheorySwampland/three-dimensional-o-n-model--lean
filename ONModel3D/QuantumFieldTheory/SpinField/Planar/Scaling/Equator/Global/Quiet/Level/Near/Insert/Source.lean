module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Insert.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Relative
import Mathlib.Tactic.Positivity

/-! Bounded observations in an unbounded tame background. The
same commutant norm budget applies after removing the clipping
from the angular background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert

open Critical Filter MeasureTheory Real UniqueCFT.Modular
open Planar.Recovery.Plane (space)
open NormedSpace (normalize)
open Polar (tame_sweep tame_closed sweep_continuous exponential exponential_ae exponential_tendsto)
open scoped Topology

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {Q : FieldLaw 2} {J : space Q →ₗᵢ[ℂ] H}
    {X : ι → Field 2 → ℝ} {a δ K σ : ℝ} {j : ι} {l : List (ℝ × ι)}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

private theorem bounded {B : Field 2 → ℝ} {b : ℝ} (hB : TraceAction M J b B)
    (hX : ∀ k, TraceAction M J 1 (X k))
    (hΩ : J (Planar.Recovery.Plane.vacuum Q) = Ω)
    (hg : AngleReach J (standard h h') ht)
    (hl : Ordered ((a,j)::l)) (hp : ∀ p ∈ (a,j)::l, p.1 < π)
    (ha : 0 < a) (hK : 0 < K) (hδ : 0 < δ)
    (he : MemLp (fun w => exp (Dyson.sweep ht (Dyson.reading hB) w)) 2 Q.toMeasure)
    (hy : J (expVector he) ≠ 0) :
    let y := J (expVector he)
    Within M (normalize y) (K • (‖y‖⁻¹ • Dyson.realize J
      (mask hX ((a,j)::l) (he.toLp _)))) (K*(K/δ)^(1/(a/π))) δ := by
  let c : Option ι → ℝ := fun i => i.elim b (fun _ => 1)
  let U : Option ι → Field 2 → ℝ := fun i => i.elim B X
  have hU (i) : TraceAction M J (c i) (U i) := by
    cases i with
    | none => exact hB
    | some k => exact hX k
  let f := fun p : ℝ × ι => (p.1,some p.2)
  let m := (a,j)::l
  have ho : Ordered (m.map f) := by
    constructor
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact hl.1 _ hq
    rw [List.pairwise_map]
    exact hl.2
  have hs : ∀ p ∈ m.map f, c p.2 ≤ 1 := by
    intro p hm
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm
    exact le_rfl
  have hv : ∀ p ∈ m.map f, p.1 < π := by
    intro p hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact hp _ hq
  have hz : response hU (m.map f) none ht π [] =
      Dyson.realize J (mask hX m (he.toLp _)) := by
    refine congrArg (Dyson.realize J) (Lp.ext ?_)
    filter_upwards [mask_ae hU (m.map f) (Dyson.density ht (hU none) π []),
      Dyson.density_ae ht (hU none) π [],mask_ae hX m (he.toLp _),he.coeFn_toLp]
      with w h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄,show Dyson.factor (U none) [] w = 1 from rfl,mul_one,
      angleProduct,List.map_map]
    rfl
  intro y
  change Within M _ (K • (‖y‖⁻¹ • Dyson.realize J (mask hX m (he.toLp _)))) _ _
  rw [← hz]
  exact response_within (j := some j) (l := l.map f) (i := none) hU hΩ hg ho hs hv ha hK hδ he hy

theorem source {b : ℕ → ℝ} {B : ℕ → Field 2 → ℝ} {x y : Lp ℝ 2 Q.toMeasure}
    (hB : ∀ n, TraceAction M J (b n) (B n))
    (hσ : 0 < σ) (hb : ∀ n, Tame Q.toMeasure rate σ (Dyson.reading (hB n)))
    (hx : Tendsto (fun n => Dyson.reading (hB n)) atTop (𝓝 x)) (hs : Dyson.sweep ht x = y)
    (he : MemLp (fun w => exp (y w)) 2 Q.toMeasure) (hy : J (expVector he) ≠ 0)
    (hX : ∀ k, TraceAction M J 1 (X k))
    (hΩ : J (Planar.Recovery.Plane.vacuum Q) = Ω)
    (hg : AngleReach J (standard h h') ht)
    (hl : Ordered ((a,j)::l)) (hp : ∀ p ∈ (a,j)::l, p.1 < π)
    (ha : 0 < a) (hK : 0 < K) (hδ : 0 < δ) :
    let z := J (expVector he)
    Within M (normalize z) (K • (‖z‖⁻¹ • Dyson.realize J
      (mask hX ((a,j)::l) (he.toLp _)))) (K*(K/δ)^(1/(a/π))) δ := by
  let Y := fun n => Dyson.sweep ht (Dyson.reading (hB n))
  have htY : Tendsto Y atTop (𝓝 y) := ((sweep_continuous ht).tendsto' x y hs).comp hx
  have hY (n) : Tame Q.toMeasure rate (π*σ) (Y n) := tame_sweep ht (hb n)
  have hu : Tame Q.toMeasure rate (π*σ) y :=
    (tame_closed Q _).mem_of_tendsto htY (.of_forall hY)
  have hτ := mul_pos pi_pos hσ
  let e := fun n => (hY n).exp_mem rate_pos hτ
  let z := fun n => J (expVector (e n))
  have hz : Tendsto z atTop (𝓝 (J (expVector he))) := Polar.expVector_tendsto hτ hY hu htY J
  have hv : Tendsto (fun n => (e n).toLp _) atTop (𝓝 (he.toLp _)) :=
    exponential_tendsto hτ hY hu htY
  have hi := hz.norm.inv₀ (norm_ne_zero_iff.mpr hy)
  have ht' := (Dyson.realize J).continuous.comp (mask hX ((a,j)::l)).continuous
  have hr := (hi.smul ((ht'.tendsto _).comp hv)).const_smul K
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hz.eventually (isOpen_ne.mem_nhds hy))
  have hN' := tendsto_add_atTop_nat N
  exact within_limit (hr.comp hN') ((hi.smul hz).comp hN')
    (fun n => bounded (hB (n+N)) hX hΩ hg hl hp ha hK hδ (e _) (hN _ (Nat.le_add_left N n)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert
end
