module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard.Planar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Screened
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable

/-! The extension kernel operates on the physical inner planar word and the outer planar word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard

open MeasureTheory Filter StatisticalMechanics
open UniqueCFT.Entropy (readPattern)
open Equator.Plane (block block_mono layer)
open Equator.Prior (flat)
open Equator.Loop.Time.Light.Wave (restrictBits)
open NonGaussian (betaChi)
open Stress.Fixed (IsBoundedObservable)
open scoped Real

local notation "Ω" => SpinConfiguration 2

set_option maxHeartbeats 1200000 in
/-- One angular mesh implements both screening estimates and the weighted marginal bound. -/
theorem screened (ν : ProbabilityMeasure Ω) (hν : IsFreeBoundaryState betaChi ν)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ r : ℕ in atTop, ∀ M ≥ K*r, ∀ H ≥ M,
      ∀ A : Ω → ℝ, IsBoundedObservable A → DependsOn A (box r : Set Site) →
        (∀ σ, 0 ≤ A σ) →
        (∀ f : Ω → ℝ, IsBoundedObservable f → DependsOn f (box r : Set Site)ᶜ →
          (∀ σ, 0 ≤ f σ ∧ f σ ≤ 2) →
          (∫ σ, A σ*f σ ∂ν.toMeasure) ≤ C*(∫ σ, f σ ∂ν.toMeasure)+2*δ) →
        ∀ᶠ k in atTop,
          Screened ν.toMeasure A
            (fun σ => readPattern (block k (layer M)) (Equator.Plane.word σ))
            (fun σ => readPattern (block k (layer H \ layer M)) (Equator.Plane.word σ))
            (restrictBits (block_mono (A := layer M \ layer r) le_rfl Finset.sdiff_subset)) C δ := by
  obtain ⟨γ,hγ,hγs,_⟩ := information_tolerance hδ (show 0 ≤ (0:ℝ) from le_rfl)
  obtain ⟨K,hK,hlimit⟩ := shielded_digits_at hν hγ
  refine ⟨K,hK,?_⟩
  filter_upwards [hlimit,eventually_ge_atTop 1] with r hr hr₁
  intro M hM H hH A hA hdep hA₀ htests
  obtain ⟨B,hB⟩ := hA.2
  let B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  obtain ⟨ε,hε,hεs,hεB⟩ := information_tolerance hδ hB'
  have ha := approximate ν (box r) hA.1 hdep hB' (fun σ => (hB σ).trans (le_max_left _ _)) hδ
  filter_upwards [hr M hM H hH hε,ha] with k hk ha'
  obtain ⟨a,ha,he⟩ := ha'
  let Y := box r
  let S₀ := shell r M
  let Z := flat (layer M \ layer r)
  let X := flat (layer H \ layer M)
  let S := Z ∪ S₀
  let W := Y ∪ S₀ ∪ Z
  have hbox : r+1 ≤ M :=
    (show r+1 ≤ 2*r by omega).trans ((Nat.mul_le_mul_right r hK).trans hM)
  obtain ⟨hW,hX,hSY,hplane⟩ := record_geometry hbox H
  have hd : Disjoint (bits k W) (bits k X) := bits_disjoint k (hX.mono_left hW)
  have hu : bits k (Y ∪ S₀) ∪ bits k Z = bits k W := (bits_union ..).symm
  have hy : bits k Y ∪ bits k S = bits k W := by
    rw [← bits_union]
    congr 1
    dsimp [S,W]
    ac_rfl
  have hz : bits k Z ⊆ bits k S := bits_mono k Finset.subset_union_left
  have hs : bits k S ⊆ bits k W := hy ▸ Finset.subset_union_right
  have hy' : bits k Y ⊆ bits k W := hy ▸ Finset.subset_union_left
  have ht (f : UniqueCFT.Entropy.Pattern (bits k S) → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 2) :
      (∫ σ, A σ * f (readPattern (bits k S) (word σ)) ∂ν.toMeasure) ≤
        C * (∫ σ, f (readPattern (bits k S) (word σ)) ∂ν.toMeasure) + 2*δ := by
    let F (σ : Ω) := f (readPattern (bits k S) (word σ))
    have hF : IsBoundedObservable F :=
      ⟨(measurable_of_countable f).comp (word_measurable measurable_word _),
        2, fun σ => (abs_of_nonneg (hf _).1).trans_le (hf _).2⟩
    have hdepF : DependsOn F (box r : Set Site)ᶜ := by
      intro σ τ hστ
      apply congrArg f
      funext j
      have hj : j.val.1 ∉ box r := Finset.disjoint_left.mp hSY (mem_bits.mp j.property).1
      exact congrArg (Equator.Plane.digit j.val.2) (hστ j.val.1 hj)
    exact htests F hF hdepF fun σ => hf _
  let project (u : UniqueCFT.Entropy.Pattern (bits k W)) := planar k (layer M) (restrictBits (bits_mono k hplane) u)
  let ex := planar k (layer H \ layer M)
  let ez := planar k (layer M \ layer r)
  let z : UniqueCFT.Entropy.Pattern (block k (layer M)) → UniqueCFT.Entropy.Pattern (block k (layer M \ layer r)) :=
    restrictBits (block_mono le_rfl Finset.sdiff_subset)
  have hcompat (u : UniqueCFT.Entropy.Pattern (bits k W)) : z (project u) = ez (restrictBits (hz.trans hs) u) := by
    funext i
    rfl
  let aw := a ∘ restrictBits hy'
  exact screened_of_finite (encoded ν) ⟨measurable_word,rfl⟩ hd hu hy hz hs hk.1 hk.2
    (hA.integrable ν) hA₀ hC ht (a := aw) hB' (fun u => ha _) he
    hγs hεs hεB project ex ez z hcompat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard
end
