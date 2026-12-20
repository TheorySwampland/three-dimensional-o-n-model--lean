module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Corridor
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.PairCluster
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Transport

/-! For an actual moment the two insertions in a fixed pair
are local forms on the complement of all remaining supports. They
give the same double insertion in either order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Wick

open Critical (RealTest)

open Function (update update_self update_of_ne update_comm)
variable {N : ℕ+} {n : ℕ} {μ : FieldLaw N} {i j : Fin n}

theorem MomentData.twoSlot_insertion (h : MomentData μ) (a : Fin n → SpinSpace N)
    (hij : i ≠ j) (f : Fin n → RealTest) (u v : RealTest) :
    twoSlot (h.insertion a i) hij f u v =
      h.moment a (update (update f i (negativeLaplace u)) j v) := by
  rw [twoSlot_apply,h.insertion_apply,laplaceTests_update_other hij.symm,laplaceTests_update_self]

theorem MomentData.double_insertion (h : MomentData μ) (a : Fin n → SpinSpace N)
    (hij : i ≠ j) (f : Fin n → RealTest) (u v : RealTest) :
    twoSlot (h.insertion a i) hij f u (negativeLaplace v) =
      twoSlot (h.insertion a j) hij.symm f v (negativeLaplace u) := by
  rw [h.twoSlot_insertion,h.twoSlot_insertion,update_comm hij]

private theorem laplace_ball {u : RealTest} {r : ℝ} {x : Point 2}
    (hu : ∀ y, r < ‖y-x‖ → u y = 0) :
    ∀ y, r < ‖y-x‖ → negativeLaplace u y = 0 := by
  have hs : tsupport (⇑u) ⊆ Metric.closedBall x r := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact le_of_not_gt fun h => hy (hu y h)
  intro y hy
  by_contra hn
  have h := hs (tsupport_negativeLaplace_subset u (subset_tsupport (negativeLaplace u) hn))
  rw [Metric.mem_closedBall,dist_eq_norm] at h
  exact hy.not_ge h

theorem Realized.localForm (h : Realized μ) (a : Fin n → SpinSpace N) (hij : i ≠ j)
    (f : Fin n → RealTest) (hf : ∀ k, HasCompactSupport (⇑(f k))) :
    LocalForm (twoSlot (h.data.insertion a i) hij f) (corridor i j f) := by
  constructor
  · intro u v hu hv hU _ hd
    rw [twoSlot_apply]
    apply h.insertion_separated
    · intro k
      by_cases hkj : k = j
      · subst k
        rwa [update_self]
      rw [update_of_ne hkj]
      by_cases hki : k = i
      · subst k
        rwa [update_self]
      rw [update_of_ne hki]
      exact hf k
    · intro k hki
      rw [update_of_ne hij,update_self]
      by_cases hkj : k = j
      · subst k
        rwa [update_self]
      rw [update_of_ne hkj,update_of_ne hki]
      exact Set.disjoint_left.mpr fun _ hx => hU hx k hki hkj
  · obtain ⟨D,hD,H⟩ := (h.cellBound hij).direction a f
    refine ⟨D,hD,fun x r M L hr hM hL u v hu hv hsu hsv => ?_⟩
    rw [h.data.twoSlot_insertion]
    exact H x r M L hr hM hL _ _ hu hv (laplace_ball hsu) hsv

theorem Realized.split_of_line (h : Realized μ) (a : Fin n → SpinSpace N) (hij : i ≠ j)
    (f : Fin n → RealTest) (hf : ∀ k, HasCompactSupport (⇑(f k)))
    (w : Point 2) (hw : w ≠ 0)
    (hs : ∀ t : ℝ, tsupport (⇑((f i).compSubConstCLM ℝ (t • w))) ⊆ corridor i j f ∧
      tsupport (⇑((f j).compSubConstCLM ℝ (t • w))) ⊆ corridor i j f) :
    h.data.insertion a i f = h.data.splitMoment {i,j} (readings a (laplaceTests i f)) := by
  have hT := h.localForm a hij f hf
  have hS := h.localForm a hij.symm f hf
  rw [corridor_comm j i] at hS
  have hd := hT.contact_derivative hS (isOpen_corridor i j f)
    (h.data.double_insertion a hij f)
  have ht := transport_pair _ (continuous_twoSlot (h.data.continuous_insertion a i) hij f)
    w (f i) (f j) (fun t k => hd k _ _
      ((hf i).comp_homeomorph (Homeomorph.subRight (t • w)))
      ((hf j).comp_homeomorph (Homeomorph.subRight (t • w))) (hs t).1 (hs t).2)
  have he := tendsto_nhds_unique (tendsto_const_nhds (x := twoSlot (h.data.insertion a i)
    hij f (f i) (f j))) ((h.tendsto_twoSlot_insertion a hij f hf w hw).congr ht)
  rwa [twoSlot_apply,Function.update_eq_self,Function.update_eq_self] at he

end Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
