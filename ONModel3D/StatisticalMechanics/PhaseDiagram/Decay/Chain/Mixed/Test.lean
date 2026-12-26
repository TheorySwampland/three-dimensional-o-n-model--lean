module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Reflection

/-! The two tests needed in the reflected quadratic form. The well can be
restored to its original radius after the planar estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {L : ℕ} {p q y : Space} {a : Fin 3} {ε : ℝ} {f g h : Fin N → ℝ}

theorem Triple.located (T : Triple p y q a L ε) (b : Bool)
    (hg : ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1)
    (hh : ∑ c ∈ Finset.univ.erase i, h c ^ 2 ≤ 1) :
    Located i ![p,y,q] (fun R => [⟨b,g,corner R p⟩,leg h (corner R y),mate b g q R]) := by
  have hin : Function.Injective ![p,y,q] := by
    intro k l he
    by_contra hkl
    fin_cases k <;> fin_cases l <;>
      first | exact T.py.1 he | exact T.py.symm.1 he | exact T.pq.1 he | exact T.pq.symm.1 he | exact T.yq.1 he | exact T.yq.symm.1 he | exact hkl rfl
  simpa only [funext (triple_row b g h p y q)] using position_table (triple_good hg hh b) hin

theorem Context.test_outer (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1)
    (hh : ∑ c ∈ Finset.univ.erase i, h c ^ 2 ≤ 1) (b : Bool)
    (hε : 0 < ε) (hp : ‖p‖ + 2 * ε < L) (hy : ‖y‖ < L) (hq : ‖q‖ < L)
    (hpy : p a ≠ y a) (hpq : p a ≠ q a) (hyq : y ≠ q)
    (dy : 3 / 2 * ε < ‖y - p‖) (dq : 3 / 2 * ε < ‖q - p‖) :
    Tendsto (fun R => defect i j ν R b f g (shell L ε p R) (corner R p)
      [leg h (corner R y),mate b g q R]) atTop (𝓝 0) := by
  obtain ⟨e,ht,he⟩ := ((triple_small hpy hpq hyq (by linarith : ‖p‖ < L) hy hq).and
    ((eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds)).exists
  have ht' := H.well_change hf (ht.located b hg hh) ht.pos he.le hp (fun k => by
    fin_cases k
    · exact .inl rfl
    · exact .inr dy
    · exact .inr dq)
  have h1 := (H.triple ht hf hg hh b).sub ht'
  rw [sub_zero] at h1
  refine h1.congr fun R => ?_
  simp only [test_eq,defect,shell]
  ring

theorem across_apart (p : Space) (a : Fin 3) (hε : 0 < ε) : Apart (2 * ε) p (slide p a (33 * ε)) := by
  have hn := slide_norm p a (t := 33 * ε) (by positivity)
  refine ⟨fun h => ?_,fun l => ?_⟩
  · rw [← h,sub_self,norm_zero] at hn
    linarith
  · by_cases hl : l = a
    · right
      rw [hl,slide_self,sub_add_cancel_left,abs_neg,abs_of_pos (by positivity)]
      linarith
    · exact .inl (slide_image _ _ _ l hl)

theorem Context.test_relic (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1)
    (b : Bool) (hε : 0 < ε) (hp : ‖p‖ + 2 * ε < L) (a : Fin 3) :
    Tendsto (fun R => defect i j ν R b f g (shell L ε p R) (corner R p)
      (relic b (-g) (corner R (slide p a (33 * ε))))) atTop (𝓝 0) := by
  cases b
  · refine H.axis_all hf hg [] hε le_rfl ?_ ?_ hp false
    · refine ⟨0,Fin.elim0,⟨fun k => k.elim0,by simp⟩,fun k => k.elim0,a,fun k => k.elim0⟩
    · simp [Clear]
  · let q := slide p a (33 * ε)
    refine H.axis_all hf hg [(false,false,q)] hε le_rfl ?_ ?_ hp true
    · refine ⟨1,fun _ => q,⟨fun k l hkl => (hkl (Subsingleton.elim _ _)).elim,?_⟩,
        fun _ => across_apart p a hε,a,fun _ => ?_⟩
      · intro d hd
        simp only [List.map_cons,List.map_nil,List.mem_singleton] at hd
        subst d
        exact ⟨0,Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by positivity))⟩
      · rw [show q a = p a + 33 * ε from slide_self _ _ _,sub_add_cancel_left,abs_neg,
          abs_of_pos (by positivity)]
        linarith
    · simp [Clear,piece,Piece.Regular]


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
