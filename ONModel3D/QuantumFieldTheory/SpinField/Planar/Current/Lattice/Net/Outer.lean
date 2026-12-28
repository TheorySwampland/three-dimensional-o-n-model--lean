module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Compare

/-!
# A cube against the far outside in the full state

Take finite volumes with the bonds cut at the gate. A weak limit of the
outer laws gives one reference law for all functions of the outside. The
center of the cube can be any site.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian MeasureTheory Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a b c : ℕ} {A C : ℝ}

/-- The two regions are compared through one law of the outside. -/
theorem centered_bound (hν : IsFreeBoundaryState betaChi ν) (ha : a < b) (hc : b + 2 < c)
    (hA : 0 < A) (hC : 0 < C) (h₁ : Cost betaChi (box b) (box a) (cubeWall b) C)
    (h₂ : ∀ m, c ≤ m →
      Cost betaChi (box m \ box b) (box m \ box (c - 1)) (cubeWall (b + 1)) A) :
    ∃ out : ProbabilityMeasure (SpinConfiguration 2), ∀ F H : Observable,
      IsBoundedObservable F → IsBoundedObservable H → DependsOn F (box a : Set Site) →
        DependsOn H {u | u ∉ box (c - 1)} →
          (∫ σ, |F σ| * |H σ| ∂ν.toMeasure) ≤ C * A *
            ((∫ σ, |F σ| ∂(freeLaw (box b)).toMeasure) * ∫ σ, |H σ| ∂out.toMeasure) := by
  obtain ⟨out, φ, hφ, ho⟩ := CompactSpace.tendsto_subseq fun m => freeLaw (box m \ box b)
  refine ⟨out, fun F H hF hH hf hh => ?_⟩
  let μ := fun s : Bool => if s then freeLaw (box b) else out
  let X := fun s : Bool => if s then F else H
  let B := fun s : Bool => if s then C else A
  let S := fun s : Bool => if s then (box a : Set Site) else {u | u ∉ box (c - 1)}
  have hν' := ((isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν).comp
    hφ.tendsto_atTop
  have hμ (s : Bool) :
      Tendsto (fun j => volumeLaw betaChi (piece b (φ j) s) 0 (exterior 0)) atTop (𝓝 (μ s)) := by
    cases s
    · exact ho
    · exact tendsto_const_nhds
  have hφ' := hφ.tendsto_atTop.eventually (eventually_ge_atTop c)
  have he := limit_estimate (Ω := fun j => box (φ j)) (D := fun j => piece b (φ j))
    (S := fun j => seen a c (φ j)) (T := fun _ => edge b) (A := S) (C := B) (F := X)
    NonGaussian.Threshold.betaChi_pos.le (fun _ => ⟨0, origin_mem _⟩)
    (by rintro (_ | _) <;> simp [B, hA, hC]) hν' hμ
    (hφ'.mono fun _ hj => pieces ha hc hj)
    (.of_forall fun j => by
      rintro (_ | _) u hu
      · exact Finset.mem_sdiff.mpr ⟨hu.2, hu.1⟩
      · exact hu.1)
    (hφ'.mono fun _ hj => by rintro (_ | _); exacts [h₂ _ hj, h₁])
    (by rintro (_ | _); exacts [hH, hF]) (by rintro (_ | _); exacts [hh, hf])
  simp only [Fintype.prod_bool] at he
  exact he

theorem outer_bound (hν : IsFreeBoundaryState betaChi ν) (ha : a < b) (hc : b + 2 < c)
    (hA : 0 < A) (hC : 0 < C) (h₁ : Cost betaChi (box b) (box a) (cubeWall b) C)
    (h₂ : ∀ m, c ≤ m →
      Cost betaChi (box m \ box b) (box m \ box (c - 1)) (cubeWall (b + 1)) A) (x : Site) :
    ∃ out : ProbabilityMeasure (SpinConfiguration 2), ∀ F H : Observable,
      IsBoundedObservable F → IsBoundedObservable H → DependsOn F (box a : Set Site) →
        DependsOn H {u | u - x ∉ box (c - 1)} →
          (∫ σ, |F (shift x σ)| * |H σ| ∂ν.toMeasure) ≤ C * A *
            ((∫ σ, |F σ| ∂(freeLaw (box b)).toMeasure) * ∫ σ, |H σ| ∂out.toMeasure) := by
  obtain ⟨out, ho⟩ := centered_bound hν ha hc hA hC h₁ h₂
  refine ⟨StatisticalMechanics.translate (-x) out, fun F H hF hH hf hh => ?_⟩
  have hinv (σ : SpinConfiguration 2) : shift (-x) (shift x σ) = σ := by
    funext u
    simp [shift, ← add_assoc]
  have hH' : IsBoundedObservable fun σ => H (shift (-x) σ) := by
    obtain ⟨h, M, hM⟩ := hH
    exact ⟨h.comp (continuous_shift _).measurable, M, fun _ => hM _⟩
  have hh' : DependsOn (fun σ => H (shift (-x) σ)) {u | u ∉ box (c - 1)} := by
    intro σ τ he
    refine hh fun u hu => he _ ?_
    simpa only [Set.mem_ofPred_eq, sub_eq_neg_add] using hu
  have hp := (NonGaussian.Threshold.state_of_free hν).stationary x
  have he := integral_map hp.aemeasurable (hF.1.abs.mul hH'.1.abs).aestronglyMeasurable
  rw [hp.map_eq] at he
  change (∫ σ, |F σ| * |H (shift (-x) σ)| ∂ν.toMeasure) =
    ∫ σ, |F (shift x σ)| * |H (shift (-x) (shift x σ))| ∂ν.toMeasure at he
  simp only [hinv] at he
  rw [← he, StatisticalMechanics.translate, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_shift _).measurable.aemeasurable hH.1.abs.aestronglyMeasurable]
  exact ho F _ hF hH' hf hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
