module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Exchange
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Route

/-! Pass the finite path switch to an infinite marked bridge.
The source-side upper bound is on a fixed outer cylinder until the
last limit, scalar-phase/README.md (15). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open MeasureTheory

variable {β : ℝ}

theorem via_exchange (hb : 0 < β) (e : LatticeBond) (x y : Site) (n : ℕ) :
    (law hb) ((Via e x y n ∩ look e n) ∩ pin e (1,0)) =
      (joint hb x y) ((Via e x y n ∩ look e n) ∩ pin e (0,1)) := by
  apply (measureReal_eq_measureReal_iff).mp
  have hv : Local ((bonds n).erase e) (Via e x y n ∩ look e n) :=
    fun ω τ h => and_congr (local_via e x y n ω τ h) (local_look e n ω τ h)
  refine exchange hb x y (Finset.notMem_erase _ _) hv ?_
  intro ω hω w hw
  rw [source_eq,source_eq]
  rcases hω.1 with ⟨hx,hy⟩|⟨hx,hy⟩
  · rw [hw x e.1 hx,hw y (target e) hy]
  · rw [hw x (target e) hx,hw y e.1 hy,mul_comm]

theorem look_blue (e : LatticeBond) :
    (⋂ n, look e n ∩ pin e (0,1)) = Blue e := by
  ext ω
  rw [Set.mem_iInter]
  constructor
  · intro h
    have hp : ω.1 e = 0 ∧ ω.2 e = 1 := Prod.mk.inj (show ticket e ω = (0,1) from (h 0).2)
    have hs : e ∈ support ω := Or.inr (hp.2 ▸ one_ne_zero)
    exact ⟨hp.1,hp.2,graph_mem_iff.mpr hs,(mem_iInter_look e ω).mp
      (Set.mem_iInter.mpr fun n => (h n).1)⟩
  · rintro ⟨ha,hb,hc⟩ n
    exact ⟨Set.mem_iInter.mp ((mem_iInter_look e ω).mpr hc.2) n,Prod.ext ha hb⟩

theorem across_le (hb : 0 < β) (e : LatticeBond) (x y : Site) :
    (law hb).real (Across e x y) ≤ (joint hb x y).real (Blue e) := by
  have hm : Monotone fun n => Via e x y n ∩ Across e x y :=
    fun _ _ h => Set.inter_subset_inter (via_mono e x y h) (Set.Subset.refl _)
  have ha : Antitone fun n => look e n ∩ pin e (0,1) :=
    fun _ _ h => Set.inter_subset_inter (look_antitone e h) (Set.Subset.refl _)
  have he : (⋃ n, Via e x y n ∩ Across e x y) = Across e x y := by
    rw [← Set.iUnion_inter,Set.inter_eq_self_of_subset_right (across_subset e x y)]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [← he,← look_blue,hm.measure_iUnion,ha.measure_iInter
    (fun n => ((local_look e n).measurable.inter (measurableSet_pin _ _)).nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩]
  refine iSup_le fun n => le_iInf fun m => ?_
  let k := max n m
  refine (measure_mono ?_).trans ((via_exchange hb e x y k).trans_le (measure_mono ?_))
  · rintro ω ⟨hv,⟨h₁,h₂,hm'⟩,_⟩
    exact ⟨⟨via_mono e x y (le_max_left n m) hv,
      Set.mem_iInter.mp ((mem_iInter_look e ω).mpr hm'.2) k⟩,Prod.ext h₁ h₂⟩
  · exact fun _ h => ⟨look_antitone e (le_max_right n m) h.1.2,h.2⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
