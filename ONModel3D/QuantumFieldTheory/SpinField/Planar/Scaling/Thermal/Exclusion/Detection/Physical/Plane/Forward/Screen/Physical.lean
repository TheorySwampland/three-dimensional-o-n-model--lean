module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Screen.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Screen.Report

/-! Transport a common forecast from the centered normal
coordinates to the original plane. Only the vacuum law is moved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics
open Stiffness.Markov (reindex reindex_symm reindex_dependsOn measurable_reindex)
open Recovery.Cell (information)
open Recovery.Block.Compact (Joint)
open Recovery.Block.Variation (cell)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving turn_embedding)
open scoped Classical Topology

variable {e : Equiv.Perm Site} {A B D : Set Site} {d : ℝ}
    {I : Type} {u : Patch.Spin → I} {H : Patch.Spin × Patch.Spin → ℝ}
    {K Y : Set Site} {S : Type} [Fintype S] {Z : S → Reading}

theorem Oracle.of_image (hp : MeasurePreserving (reindex (N := 2) e) vacuum vacuum)
    (he : MeasurableEmbedding (reindex (N := 2) e))
    (ho : Oracle (e '' A) (e '' K) (e '' Y) (fun s => Z s ∘ reindex e) d) :
    Oracle A K Y Z d := by
  intro T _ _ _ g hg hy
  have hg' := hg.comp hp.measurable
  have hy' := reindex_dependsOn (Screen.image_iff e Y) hy
  obtain ⟨R,hr,hs,hf⟩ := ho _ hg' hy'
  let R' := fun s i => R s i ∘ reindex (N := 2) e.symm
  have hv (s) : Split (R' s) :=
    ⟨fun i => ⟨((hr s).1 i).1.comp (reindex _).continuous.measurable,
      fun _ => ((hr s).1 i).2 _⟩,fun _ => (hr s).2 _⟩
  refine ⟨R',hv,fun s i => reindex_dependsOn (Screen.inverse_iff e K) (hs s i),?_⟩
  intro F hF hA hb
  let F' := fun s i => F s i ∘ reindex (N := 2) e
  have h₁ := hf F' (fun s i => (hF s i).comp hp.measurable)
    (fun s i => reindex_dependsOn (Screen.image_iff e A) (hA s i)) (fun _ _ _ => hb _ _ _)
  have h₂ := hp.integral_comp he (discrepancy g Z R' F)
  rw [← h₂]
  simpa only [discrepancy,R',F',Function.comp_apply,reindex_symm] using h₁

theorem Forecast.of_image (hp : MeasurePreserving (reindex (N := 2) e) vacuum vacuum)
    (he : MeasurableEmbedding (reindex (N := 2) e))
    (ho : Forecast (e '' A) (e '' K) (e '' Y) (fun s => Z s ∘ reindex e) d) :
    Forecast A K Y Z d := by
  intro C hC T _ _ _ g hg hy
  refine Oracle.of_image hp he ?_ g hg hy
  rw [← Finset.coe_image]
  apply ho
  rw [Finset.coe_image]
  exact Set.image_mono hC

namespace Screen

theorem physical {ν : ProbabilityMeasure Patch.Spin} {X : ℝ} {U : Equator.Window.Ramp.Panel}
    {J : Type} {v : Patch.Spin → J} {P W : Finset Site} {N : ℕ}
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (hp : MeasurePreserving (reindex (N := 2) e) vacuum vacuum)
    (he : MeasurableEmbedding (reindex (N := 2) e))
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hd : 0 < d) (hd' : d ≤ 1)
    (hP : Disjoint Y (P : Set Site)) (hK : Disjoint Y (W : Set Site))
    (hU : (U.support : Set Site) ⊆ e '' A ∪ e '' B)
    (hc : Screens ν (P.image e) (W.image e) (e '' Y) U X d)
    (hD : (↑(P ∪ W) : Set Site) ∪ Y ⊆ D)
    (hu : Accurate A (B ∪ D) u d) (hv : Accurate B (A ∪ D) v d)
    (hN : 0 < N) (hcost : (Fintype.card (I × J):ℝ) * (1/N * 2) ≤ d) :
    ∃ y : I × J → Code I J N → ℝ,
      (∀ k s, y k s ∈ Set.Icc (0:ℝ) 1) ∧ (∀ k, ∑ s, y k s = 1) ∧
        Forecast (P ∪ W : Finset Site) W Y (fun s σ => y (u σ,v σ) s) (8*d) := by
  have h₁ := hu.image hp he
  have h₂ := hv.image hp he
  rw [Set.image_union] at h₁ h₂
  have dis (F : Finset Site) (h : Disjoint Y (F : Set Site)) :
      Disjoint (e '' Y) (F.image e : Finset Site) := by
    rw [Finset.coe_image]
    exact (Set.disjoint_image_iff e.injective).mpr h
  have hs : (↑(P.image e ∪ W.image e) : Set Site) ∪ e '' Y ⊆ e '' D := by
    rw [← Finset.image_union,Finset.coe_image,← Set.image_union]
    exact Set.image_mono hD
  obtain ⟨y,hy,ho,hr⟩ := finite_report hν hd hd' (dis _ hP) (dis _ hK) hU hc hs h₁ h₂ hN hcost
  refine ⟨y,hy,ho,Forecast.of_image hp he ?_⟩
  rw [← Finset.coe_image,Finset.image_union,← Finset.coe_image]
  exact hr

end Screen

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
