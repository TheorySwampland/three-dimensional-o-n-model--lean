module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Single.Variation

/-! The retained long tuples begin at the center. In dimension two
or three, one of the two predetermined shells separates a single
record from all remaining records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Posterior

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}
    {b : Bool} {x : Point 2} {g : SpinGroup 3} {L R E δ : ℝ} {n : ℕ}

theorem span_from_root {i : Fin n → Grid.Net.Index N.k R} {η : Height.Label}
    (h : ¬Chain.close (N.fixed W ν b R x g η) L n i) :
    ∃ j, L / 4 < ‖N.relative g (i j)‖ := by
  by_contra! hh
  apply h
  intro j k
  rw [Geometry.interaction_radius]
  change radius (N.relative g (i j) - N.relative g (i k)) ≤ L
  exact (Scaling.Collision.Ring.radius_le_two_norm _).trans
    (by linarith only [norm_sub_le (N.relative g (i j)) (N.relative g (i k)),hh j,hh k])

theorem record_band (ν : Grid.Law) (η : Height.Label)
    {j : Grid.Net.Index N.k (N.depth b)} {z : Bool}
    (hs : N.support b x g j ⊆ N.singleBand b L δ z) (t : Axis) :
    let T := N.fixed W ν b (N.depth b) x g η
    DependsOn (Posterior.record T.signal T.velocity j t) (N.singleBand b L δ z : Set Site) := by
  have h := N.fixed_support W (b := b) le_rfl ν x g η j
  exact Height.Endpoint.record_depends (fun a => (h.1 a).mono (Finset.coe_subset.mpr hs))
    (fun a => (h.2 t a).mono (Finset.coe_subset.mpr hs))

theorem single_tail (hL : 65536 ≤ L)
    (h : ∀ δ, shellScale δ → N.annularTV W ν b L (N.depth b) δ x g ≤ E)
    (hn : n ≤ 3) :
    Trim.MeanTail Height.law.toMeasure (N.fixed W ν b (N.depth b) x g)
      ν (N.depth b) L n E := by
  rintro i ⟨η,hi,he⟩
  obtain ⟨j,hj⟩ := N.span_from_root W he
  obtain ⟨⟨hn₀,hr⟩,_,_⟩ := hi
  let z := fun t => ‖N.relative g (i t)‖
  have h₀ : z ⟨0,hn₀⟩ = 0 := by
    change i ⟨0,hn₀⟩ = Grid.Net.origin N.k (N.depth b) at hr
    unfold z
    rw [hr,N.relative_root,norm_zero]
  obtain ⟨δ,hδ,l,hl⟩ := separate_distances hn (by linarith : 0 < L) z h₀ hj
  have hδ' : 1 ≤ δ * L := by
    rcases hδ with rfl | rfl <;> linarith
  have ht := N.measurable_fixed W ν b (N.depth b) x g
  let T := N.fixed W ν b (N.depth b) x g
  let A := N.singleBand b L δ true
  let B := N.singleBand b L δ false
  refine ⟨l,?_⟩
  intro f
  rcases hl with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Trim.mean_distance_tv Height.law.toMeasure ν ht i f l (A := A) (B := B)
      (fun θ => N.record_band W ν θ (N.support_near hδ' ha) (f l))
      (fun θ t hne => N.record_band W ν θ (N.support_far hδ' (hb t hne)) (f t))
      (h δ hδ)
  · have hs : (∫ θ, Height.Endpoint.tv ν (T θ).signal B A ∂Height.law.toMeasure) ≤ E := by
      refine le_trans (le_of_eq (integral_congr_ae ?_)) (h δ hδ)
      exact .of_forall fun θ => Height.Endpoint.tv_symm ν (Trim.fixed_signal ht θ) B A
    exact Trim.mean_distance_tv Height.law.toMeasure ν ht i f l (A := B) (B := A)
      (fun θ => N.record_band W ν θ (N.support_far hδ' ha) (f l))
      (fun θ t hne => N.record_band W ν θ (N.support_near hδ' (hb t hne)) (f t)) hs

theorem singleBudget (hL : 65536 ≤ L) (hle : L ≤ N.depth b)
    (h : N.SingleTV W ν b L E) : N.SingleBudget W ν b L E := by
  refine ⟨hle,?_⟩
  intro x g n hn
  exact ⟨N.single_close W (by linarith) hle (h x g).1 n,
    N.single_tail W hL (h x g).2 (by omega)⟩

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
