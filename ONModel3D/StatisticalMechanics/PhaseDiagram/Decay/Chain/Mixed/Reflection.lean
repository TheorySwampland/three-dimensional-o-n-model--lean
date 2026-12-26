module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Triple

/-! A second arbitrary magnetic label in the reflected test. First take a scaled
point, use the planar estimate for its error, then recover the signed well. -/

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
  {L R : ℕ} {p q y : Space} {a : Fin 3} {ε : ℝ} {f g h : Fin N → ℝ}

/-- The planar error bound with the contraction term subtracted. -/
theorem Context.site_error (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1)
    (hh : ∑ c ∈ Finset.univ.erase i, h c ^ 2 ≤ 1) (b : Bool) (x u v t : Site)
    (d : ℝ) (hd : 0 ≤ d) :
    let F := fun r s => d * mean i j ν R [leg r x,⟨b,g,u⟩,leg s v,⟨b,-g,t⟩] -
      multiplier i j ν R b r g * mean i j ν R (relic b g u ++ [leg s v,⟨b,-g,t⟩])
    |F f h - ((1 - ratio i f g) * F g h + ratio i f g * F (-g) h)| ≤ F g (-g) := by
  have hw : Planar g [⟨b,g,u⟩,⟨b,-g,t⟩] := by
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl <;> simp
  have ht := H.plane_error (R := R) hf hg hh hw x v
  have he (r s : Fin N → ℝ) :
      mean i j ν R [leg r x,⟨b,g,u⟩,leg s v,⟨b,-g,t⟩] =
      mean i j ν R [leg r x,leg s v,⟨b,g,u⟩,⟨b,-g,t⟩] :=
    mean_perm (List.Perm.cons _ (List.Perm.swap _ _ _))
  dsimp only
  simp only [he]
  rw [multiplier_plane hg]
  have hz : multiplier i j ν R b g g = 0 := by simp [multiplier,skew_unit hg]
  rw [hz,zero_mul,zero_mul,sub_zero,sub_zero]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht hd)
  rw [← abs_of_nonneg hd,← abs_mul,abs_of_nonneg hd]
  congr 1
  ring

theorem Context.triple (H : Context i j β ν) (T : Triple p y q a L ε)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1)
    (hh : ∑ c ∈ Finset.univ.erase i, h c ^ 2 ≤ 1) (b : Bool) :
    Tendsto (fun R => defect i j ν R b f g (shell L ε p R) (corner R p)
      [leg h (corner R y),mate b g q R]) atTop (𝓝 0) := by
  let F (r s : Fin N → ℝ) (z : ℝ × ℕ) := z.1 * mean i j ν z.2
      [leg r (corner z.2 (slide p a z.1)),⟨b,g,corner z.2 p⟩,leg s (corner z.2 y),mate b g q z.2] -
    multiplier i j ν z.2 b r g * mean i j ν z.2
      (relic b g (corner z.2 p) ++ [leg s (corner z.2 y),mate b g q z.2])
  have hs (r : Bool) (s : Fin N → ℝ) (hs : ∑ c ∈ Finset.univ.erase i, s c ^ 2 ≤ 1) :
      Tendsto (F (orient g r) s) near (𝓝 0) := by
    have hr : ∑ c ∈ Finset.univ.erase i, orient g r c ^ 2 ≤ 1 := by
      cases r <;> simpa only [orient,ite_true,Bool.false_eq_true,ite_false,Pi.neg_apply,neg_sq] using hg.le
    have ht := (H.triple_extract T hr hg hs b).add ((H.triple_plane T hg hs b r).comp near_snd)
    rw [zero_add] at ht
    refine ht.congr fun z => ?_
    simp only [F,Function.comp_apply,defect,sub_add_sub_cancel]
  have hng : ∑ c ∈ Finset.univ.erase i, (-g) c ^ 2 ≤ 1 := by
    simpa only [Pi.neg_apply,neg_sq] using hg.le
  have hs1 : Tendsto (fun z => (1 - ratio i f g) * F g h z + ratio i f g * F (-g) h z) near (𝓝 0) := by
    have ht := ((hs true h hh).const_mul (1 - ratio i f g)).add ((hs false h hh).const_mul (ratio i f g))
    rw [mul_zero,mul_zero,add_zero] at ht
    exact ht
  have hs2 : Tendsto (fun z => F f h z - ((1 - ratio i f g) * F g h z + ratio i f g * F (-g) h z))
      near (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hs true (-g) hng)
        (.of_forall fun _ => abs_nonneg _) ?_)
    filter_upwards [near_pos] with z hz
    exact H.site_error hf hg hh b _ _ _ _ _ hz.le
  have ht := (hs2.add hs1).sub (H.triple_extract T hf hg hh b)
  rw [add_zero,sub_zero] at ht
  refine near_const (ht.congr fun z => ?_)
  rw [sub_add_cancel]
  simp only [F,defect]
  ring


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
