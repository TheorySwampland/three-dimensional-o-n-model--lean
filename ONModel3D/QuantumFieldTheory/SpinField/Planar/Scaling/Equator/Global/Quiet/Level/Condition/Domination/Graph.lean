module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Ghost.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall

/-! A positive field on the exterior is an extra family of bonds.
The two pinned partition functions on the retained component are
unchanged, so the same marginal comparison applies in this field. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Domination

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Twist
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge.Prediction (density integral_density free_density)
open Stress.Fixed (exterior Observable)
open Stress.Fixed.Construction.WallGate

variable {Λ S D T : Finset Site} {a : ↥Λ → ℝ} {C : ℝ}

private theorem added {I E : Type} [DecidableEq I]
    {x y : E → I} {J L : E → ℝ} {U O V : Finset I}
    (h : Separates x y J L U O V) {p : I → ℝ} (hp : 0 ≤ p) {o : I}
    (ho : o ∉ O) (hz : ∀ i ∈ O, p i = 0) :
    Separates (Sum.elim x id) (Sum.elim y fun _ => o) (Sum.elim J p) (Sum.elim L fun _ => 0)
      U O V := by
  refine ⟨h.observed,h.disjoint,?_,?_,?_,?_⟩
  · rintro (e|i)
    · exact h.nonneg e
    · exact le_rfl
  · rintro (e|i)
    · exact h.le e
    · exact hp i
  · rintro (e|i) he
    · exact h.inside e he
    · exact (he rfl).elim
  · rintro (e|i) he
    · exact h.outside e he
    · exact (hz i (he.resolve_right ho)).symm

private theorem expand (o : ↥Λ) (D : Finset Site) (a : ↥Λ → ℝ) (z : ↥Λ → Circle) :
    graphWeight (Sum.elim (first o) id) (Sum.elim (last o) fun _ => o)
      (Sum.elim (XY.freeCoupling betaChi D Λ) a) z =
      induced betaChi o D z * Real.exp (∑ i, a i * XY.re (z i / z o)) := by
  rw [graphWeight,Fintype.sum_sum_type,Real.exp_add]
  rfl

private theorem retained (o : ↥Λ) (D : Finset Site) :
    graphWeight (Sum.elim (first o) id) (Sum.elim (last o) fun _ => o)
      (Sum.elim (XY.freeCoupling betaChi D Λ) fun _ => 0) = induced betaChi o D := by
  funext z
  rw [expand]
  simp

private theorem graph_average (o : ↥Λ) (ha : 0 ≤ a) {F : Observable} (hf : Continuous F) :
    (∫ σ, F σ ∂(graphLaw (ghost betaChi_pos.le o ha) (exterior 0)).toMeasure) =
      LayerBridge.Twist.average (graphWeight (Sum.elim (first o) id) (Sum.elim (last o) fun _ => o)
        (Sum.elim (XY.freeCoupling betaChi Λ Λ) a)) (sample Λ F) := by
  let g := ghost betaChi_pos.le o ha
  let W := graphWeight (Sum.elim (first o) id) (Sum.elim (last o) fun _ => o)
    (Sum.elim (XY.freeCoupling betaChi Λ Λ) a)
  have hw (η : Pattern 2 Λ) : W (XY.points ↥Λ η) = density g 1 η := by
    unfold W g
    rw [expand,induced_weight betaChi o (Finset.Subset.refl Λ),ghost_density,free_density]
    simp only [XY.inner_eq]
    rfl
  have hp (H : (↥Λ → Circle) → ℝ) :=
    (XY.points_preserving ↥Λ).integral_comp (XY.points ↥Λ).measurableEmbedding H
  change (∫ σ, F σ ∂(graphLaw g (exterior 0)).toMeasure) = LayerBridge.Twist.average W (sample Λ F)
  rw [graphLaw,ProbabilityMeasure.toMeasure_map,integral_map (continuous_fill Λ _).measurable.aemeasurable
    hf.aestronglyMeasurable,integral_pattern,← integral_density,LayerBridge.Twist.average,← hp W,
    ← hp (fun z => sample Λ F z * W z)]
  simp only [hw,sample,Homeomorph.symm_apply_apply]

theorem graph_bound (o : ↥Λ) (ha : 0 ≤ a) (ho : o.val ∉ D) (hz : ∀ i : ↥Λ, i.val ∈ D → a i = 0)
    (hD : D ⊆ Λ) (hs : S ⊆ D) (ht : T ⊆ D) (hd : Disjoint S T) (hn : neighborhood (D \ T) ⊆ D)
    (hc : 0 < C) (h : Cost betaChi D S T C)
    {F : Observable} (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ) (hl : DependsOn F (S : Set Site)) :
    (∫ σ, F σ ∂(graphLaw (ghost betaChi_pos.le o ha) (exterior 0)).toMeasure) ≤
      C * ∫ σ, F σ ∂(volumeLaw betaChi D 0 (exterior 0)).toMeasure := by
  have hF : Family Λ (fun _ : Unit => D) (fun _ => S) (fun _ => T) :=
    ⟨fun _ => hD,fun _ _ he => (he (Subsingleton.elim _ _)).elim,fun _ => hs,fun _ => ht,
      fun _ => hd,fun _ => Finset.inter_subset_left.trans hn⟩
  have hu (A : Finset Site) : unionOf (fun _ : Unit => A) = A := by
    ext x
    simp
  have hsep := hF.separates betaChi_pos.le o
  have he : Stress.Fixed.Construction.WallGate.retained betaChi Λ (fun _ : Unit => D) =
      XY.freeCoupling betaChi D Λ := by
    funext e
    simp [Stress.Fixed.Construction.WallGate.retained]
  rw [he,hu,hu,hu] at hsep
  have hx := added hsep ha (o := o) (fun h => ho (Finset.mem_sdiff.mp (mem_region.mp h)).1)
    (fun i hi => hz i (Finset.mem_sdiff.mp (mem_region.mp hi)).1)
  rw [graph_average o ha hf,← average_induced betaChi o hD hf (hl.mono (Finset.coe_subset.mpr hs)),
    ← retained o D]
  exact average_upper hx hc (by rw [retained]; exact h.pinBound o hD)
    (continuous_sample hf) (fun _ => hp _) (sample_depends (hs.trans hD) hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Domination
end
