module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Read
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Visible
import Mathlib.Tactic.Linarith

/-! A blue mark of zero sourceless probability has vanishing mean
two-source mass, scalar-phase/README.md (18). The finite window is fixed
before taking the spatial average. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory
open scoped Topology

private def blueWindow (e : LatticeBond) (n : ℕ) : Set Net :=
  {ω | ω.1 e = 0 ∧ ω.2 e = 1 ∧ ω ∈ look e n}

private theorem blueWindow_finite (e : LatticeBond) (n : ℕ) :
    ∃ (S : Finset LatticeBond) (T : Finset (Record S)), blueWindow e n = record S ⁻¹' ↑T := by
  let S := insert e ((bonds n).erase e)
  refine ⟨S,(Set.toFinite (record S '' blueWindow e n)).toFinset,?_⟩
  rw [Set.Finite.coe_toFinset]
  refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
  rintro ω ⟨τ,⟨h₁,h₂,h₃⟩,h⟩
  have eq (d : LatticeBond) (hd : d ∈ S) : τ.1 d = ω.1 d ∧ τ.2 d = ω.2 d :=
    Prod.mk.inj (congrFun h ⟨d,hd⟩)
  obtain ⟨ha,hb⟩ := eq e (Finset.mem_insert_self _ _)
  refine ⟨ha.symm.trans h₁,hb.symm.trans h₂,(local_look e n τ ω ?_).mp h₃⟩
  intro d hd
  obtain ⟨hx,hy⟩ := eq d (Finset.mem_insert_of_mem hd)
  simp only [support,Set.mem_ofPred_eq,hx,hy]

private theorem blueWindow_iInter (e : LatticeBond) : (⋂ n, blueWindow e n) = Blue e := by
  ext ω
  rw [Set.mem_iInter]
  constructor
  · intro h
    have hi := (mem_iInter_look e ω).mp (Set.mem_iInter.mpr fun n => (h n).2.2)
    have hs : e ∈ support ω := Or.inr ((h 0).2.1 ▸ one_ne_zero)
    exact ⟨(h 0).1,(h 0).2.1,graph_mem_iff.mpr hs,hi⟩
  · rintro ⟨h₁,h₂,h₃⟩ n
    exact ⟨h₁,h₂,Set.mem_iInter.mp ((mem_iInter_look e ω).mpr h₃.2) n⟩

variable {β : ℝ}

private theorem blueWindow_limit (hb : 0 < β) (e : LatticeBond) :
    Tendsto (fun n => (law hb).real (blueWindow e n)) atTop (𝓝 ((law hb).real (Blue e))) := by
  have hm (n : ℕ) : MeasurableSet (blueWindow e n) := by
    obtain ⟨S,T,hT⟩ := blueWindow_finite e n
    rw [hT]
    exact record_measurable S T.measurableSet
  have ha : Antitone (blueWindow e) :=
    fun _ _ h _ hω => ⟨hω.1,hω.2.1,look_antitone e h hω.2.2⟩
  have ht := tendsto_measure_iInter_atTop (μ := law hb) (s := blueWindow e)
    (fun n => (hm n).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [blueWindow_iInter] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

private theorem average_window_le (hb : 0 < β) {A B : Set Net} (h : A ⊆ B) (l : ℕ) :
    average l (fun x y => (joint hb x y).real A) ≤
      average l (fun x y => |residual hb B x y|) + (law hb).real B := by
  have hp (x y : Site) : (joint hb x y).real A ≤ |residual hb B x y| + (law hb).real B := by
    have h₁ : (joint hb x y).real A ≤ (joint hb x y).real B := measureReal_mono h
    have h₂ := mul_le_of_le_one_right (measureReal_nonneg (μ := law hb) (s := B))
      (joint_le_one hb x y Set.univ)
    have h₃ := le_abs_self (residual hb B x y)
    unfold residual at *
    linarith only [h₁,h₂,h₃]
  refine (average_mono l hp).trans_eq ?_
  have hn : 0 < ((box l).card : ℝ) := by rw [Pressure.box_card]; positivity
  simp only [average,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,add_div]
  rw [← mul_assoc,← sq,mul_div_cancel_left₀ _ (pow_ne_zero 2 hn.ne')]

theorem blue_average (hb : 0 < β) (e : LatticeBond) (hu : law hb (Blue e) = 0) :
    Tendsto (fun l => average l (fun x y => (joint hb x y).real (Blue e))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht := blueWindow_limit hb e
  rw [(measureReal_eq_zero_iff).mpr hu] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
  obtain ⟨S,T,hT⟩ := blueWindow_finite e n
  have hv := residual_finite hb S T
  rw [← hT,Vanish] at hv
  have hi : Blue e ⊆ blueWindow e n := by rw [← blueWindow_iInter]; exact Set.iInter_subset _ n
  filter_upwards [hv.eventually (gt_mem_nhds (half_pos he))] with l hl
  have hp : 0 ≤ average l (fun x y => (joint hb x y).real (Blue e)) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg)
      (sq_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]
  exact (average_window_le hb hi l).trans_lt ((add_lt_add hl hn).trans_eq (add_halves ε))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
