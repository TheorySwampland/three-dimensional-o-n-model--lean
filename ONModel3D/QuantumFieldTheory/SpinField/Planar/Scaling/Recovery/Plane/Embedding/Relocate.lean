module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Pull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Convergence to a magnetic reading is independent of the chosen
realization. Both couplings need only converge on individual field
evaluations and have the specified marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding

open Critical Scaling Filter MeasureTheory Transport
open UniqueCFT.Entropy.Kosaki (complexVector realPart imagPart complexVector_parts)
open scoped Topology

variable {Ξ Ξ' Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ξ'] [MeasurableSpace Ω]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {τ : Measure Ξ'} [IsProbabilityMeasure τ]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μ : FieldLaw 2} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {F : ℕ → Ω → Field 2}
    {π' : ℕ → Ξ' → Ω} {G' : Ξ' → Field 2}
    (r : Realization ρ ν μ π G F) (r' : Realization τ ν μ π' G' F)

theorem relocate_real {u : ℕ → Lp ℝ 2 ν} {x : Lp ℝ 2 μ.toMeasure}
    (hu : Tendsto (fun n => embed (r.mesh n) (u n)) atTop (𝓝 (embed r.field x))) :
    Tendsto (fun n => embed (r'.mesh n) (u n)) atTop (𝓝 (embed r'.field x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε/5 := by positivity
  obtain ⟨y,hy,⟨Y,hY,he⟩⟩ := Metric.dense_iff.mp (Transport.total μ) x (ε/5) hd
  let v n := (hY.memLp_comp ν (r.measurable n)).toLp _
  have h₁ : Tendsto (fun n => embed (r.mesh n) (v n)) atTop (𝓝 (embed r.field y)) :=
    (Transport.tendsto_iff
      (fun n => embedded (r.mesh n) (hY.memLp_comp ν (r.measurable n)).coeFn_toLp)
      (embedded r.field he)).mpr (r.square hY)
  have h₂ : Tendsto (fun n => embed (r'.mesh n) (v n)) atTop (𝓝 (embed r'.field y)) :=
    (Transport.tendsto_iff
      (fun n => embedded (r'.mesh n) (hY.memLp_comp ν (r.measurable n)).coeFn_toLp)
      (embedded r'.field he)).mpr (r'.square hY)

  have hxy : dist y x < ε / 5 := hy
  have ht := hu.dist h₁
  simp only [LinearIsometry.dist_map] at ht
  filter_upwards [ht.eventually_lt_const (show dist x y < ε/5 by rwa [dist_comm]),
    Metric.tendsto_nhds.mp h₂ _ hd] with n hn hm
  refine (dist_triangle4 _ (embed (r'.mesh n) (v n)) (embed r'.field y) _).trans_lt ?_
  rw [LinearIsometry.dist_map,LinearIsometry.dist_map]
  linarith only [hn,hm,hxy,hε]

private theorem part {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {ρ : Measure Ξ} {ν : Measure Ω} {s : Ξ → Ω} (hs : MeasurePreserving s ρ ν)
    (L : ℂ →L[ℝ] ℝ) (x : Lp ℂ 2 ν) :
    L.compLpL 2 ρ (pull hs x) = embed hs (L.compLp x) := by
  symm
  apply Lp.ext
  refine (embedded hs (L.coeFn_compLp' x)).trans ?_
  exact ((L.coeFn_compLp' (pull hs x)).trans
    ((Lp.coeFn_compMeasurePreserving x hs).fun_comp L)).symm

theorem relocate {u : ℕ → Lp ℂ 2 ν} {x : Lp ℂ 2 μ.toMeasure}
    (hu : Tendsto (fun n => pull (r.mesh n) (u n)) atTop (𝓝 (pull r.field x))) :
    Tendsto (fun n => pull (r'.mesh n) (u n)) atTop (𝓝 (pull r'.field x)) := by
  have h (L : ℂ →L[ℝ] ℝ) :
      Tendsto (fun n => pull (r'.mesh n) (complexVector (L.compLp (u n))))
        atTop (𝓝 (pull r'.field (complexVector (L.compLp x)))) := by
    have ht := ((L.compLpL 2 ρ).continuous.tendsto _).comp hu
    simp only [Function.comp_def,part] at ht
    simp only [pull_complexVector]
    exact ((Complex.ofRealCLM.compLpL 2 τ).continuous.tendsto _).comp (relocate_real r r' ht)
  have ht := (h Complex.reCLM).add ((h Complex.imCLM).const_smul Complex.I)
  change Tendsto (fun n => pull (r'.mesh n) (complexVector (realPart (u n))) +
    Complex.I • pull (r'.mesh n) (complexVector (imagPart (u n)))) atTop
    (𝓝 (pull r'.field (complexVector (realPart x)) +
      Complex.I • pull r'.field (complexVector (imagPart x)))) at ht
  simpa only [← map_smul,← map_add,complexVector_parts] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding
end
