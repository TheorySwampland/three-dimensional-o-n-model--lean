module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Slot
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction

/-! Critical words in which the directions of the bonds are changed freely.
When the difference of two directions is negligible, one magnetic
measurement replaces all bonds and the common limit forgets the directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Stress.Fixed
open Exterior
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {m n : ℕ}
    {X : Config 2 m} {Y : Config 2 n}

/-- The bond of the first direction minus the bond of direction d. -/
def gap (d : Fin 3) : C(SpinConfiguration 2,ℝ) := bondValue 2 (0,0) - bondValue 2 (0,d)

/-- The directions of a critical bond agree in the thermal unit. -/
def Isotropic (ν : Bond.State) : Prop :=
  (∀ d : Fin 3, readings ν (bondValue 2 (0,d)) = readings ν (bondValue 2 (0,0))) ∧
  ∀ a > (0:ℝ), ∀ ε > (0:ℝ), ∀ d : Fin 3, ∀ᶠ n : ℕ in atTop,
    prediction ((Unit.p ν n)⁻¹ • ⇑(gap d)) ⌊a * (n:ℝ)⌋₊ ≤ ε

private theorem source_change (hi : Isotropic ν) (R : ℕ) (d : Fin 3) (G : Observable) :
    source ν R d - G = (Unit.p ν R)⁻¹ • ⇑(gap d) + (source ν R 0 - G) := by
  funext σ
  change (Unit.p ν R)⁻¹ * (readings ν (bondValue 2 (0,d)) - bondValue 2 (0,d) σ) - G σ =
    (Unit.p ν R)⁻¹ * (bondValue 2 (0,0) σ - bondValue 2 (0,d) σ) +
      ((Unit.p ν R)⁻¹ * (readings ν (bondValue 2 (0,0)) - bondValue 2 (0,0) σ) - G σ)
  rw [hi.1 d]
  ring

/-- One measurement for all directions on both meshes. -/
theorem Isotropic.approx (hi : Isotropic ν) (h : Prepared ν hS p u hu v hv)
    (hu' : Tendsto u atTop atTop) (hv' : Tendsto v atTop atTop) {a ε : ℝ} (ha : 0 < a)
    (hε : 0 < ε) : ∃ F : Bond.Test, ∀ d : Fin 3,
      Approx ν hS p u hu a (fun i => source ν (u i) d) ε F ∧
      Approx ν hS p v hv a (fun i => source ν (v i) d) ε F := by
  obtain ⟨F,_,h₁,h₂⟩ := h.approx hu' hv' ha (half_pos hε) 0
  refine ⟨F,fun d => ⟨?_,?_⟩⟩
  · exact change hi hu' ha hε h₁ d
  exact change hi hv' ha hε h₂ d
where
  change {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {F : Bond.Test} (hi : Isotropic ν)
      (hu' : Tendsto u atTop atTop) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
      (h : Approx ν hS p u hu a (fun i => source ν (u i) 0) (ε/2) F) (d : Fin 3) :
      Approx ν hS p u hu a (fun i => source ν (u i) d) ε F := by
    filter_upwards [h,hu'.eventually (hi.2 a ha _ (half_pos hε) d)] with i hi₁ hi₂
    refine ⟨hi₁.1,?_⟩
    rw [source_change hi]
    have hb₁ : IsBoundedObservable ((Unit.p ν (u i))⁻¹ • ⇑(gap d)) :=
      (IsBoundedObservable.of_continuous (gap d).continuous).smul _
    have hb₂ : IsBoundedObservable (source ν (u i) 0 - shade ν hS p u hu F i) :=
      (local_source ν (u i) 1 0).1.sub hi₁.1.1
    exact (prediction_add_le hb₁ hb₂ _).trans ((add_le_add hi₂ hi₁.2).trans_eq (add_halves ε))

theorem component_axes (hν : IsFreeBoundaryState betaChi ν) (hs : StrictMono u) (ht : StrictMono v)
    (hj : Joint ν hS p u hu v hv) (ht' : Prepared ν hS p u hu v hv) (ho : Isotropic ν)
    (hp : Spins ν hS p u hu v hv) (hi : Function.Injective X) (hy : Function.Injective Y)
    (hc : ∀ i j, Y i ≠ X j) (d d' : Fin n → Fin 3) (l : Fin m → Fin 2) :
    share u hu v hv (Sum.elim Y X)
      (fun z => scoreAt ν z (slot ν S p u hu d l))
      (fun z => scoreAt ν z (slot ν S p v hv d' l)) := by
  have he : Function.Injective (Sum.elim Y X) := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (hy h)
    · exact (hc i j h).elim
    · exact (hc j i h.symm).elim
    · exact congrArg Sum.inr (hi h)
  refine commonProduct hν hs ht hj he (local_slot ν S p u hu d l) (local_slot ν S p v hv d' l) ?_
  rintro a ha ε hε (j|j)
  · obtain ⟨F,hF⟩ := ho.approx ht' hs.tendsto_atTop ht.tendsto_atTop ha hε
    exact ⟨F,(hF (d j)).1,(hF (d' j)).2⟩
  exact hp a ha ε hε (l j)

/-- The common limit does not depend on the directions. -/
theorem component_free (hν : IsFreeBoundaryState betaChi ν) (hs : StrictMono u) (ht : StrictMono v)
    (hj : Joint ν hS p u hu v hv) (ht' : Prepared ν hS p u hu v hv) (ho : Isotropic ν)
    (hp : Spins ν hS p u hu v hv) (hi : Function.Injective X) (hy : Function.Injective Y)
    (hc : ∀ i j, Y i ≠ X j) (l : Fin m → Fin 2) :
    ∃ c : ℝ, ∀ d : Fin n → Fin 3,
      (∀ z, Centers u hu z (Sum.elim Y X) →
        Tendsto (scoreAt ν z (slot ν S p u hu d l)) atTop (𝓝 c)) ∧
      ∀ z, Centers v hv z (Sum.elim Y X) →
        Tendsto (scoreAt ν z (slot ν S p v hv d l)) atTop (𝓝 c) := by
  have h := component_axes hν hs ht hj ht' ho hp hi hy hc (l := l)
  obtain ⟨c,h₁,h₂⟩ := h 0 0
  have hz₁ := rounded_centers hs hu (Sum.elim Y X)
  have hz₂ := rounded_centers ht hv (Sum.elim Y X)
  refine ⟨c,fun d => ⟨?_,?_⟩⟩
  · obtain ⟨c',h₃,h₄⟩ := h d 0
    rwa [tendsto_nhds_unique (h₄ _ hz₂) (h₂ _ hz₂)] at h₃
  obtain ⟨c',h₃,h₄⟩ := h 0 d
  rwa [tendsto_nhds_unique (h₃ _ hz₁) (h₁ _ hz₁)] at h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis
