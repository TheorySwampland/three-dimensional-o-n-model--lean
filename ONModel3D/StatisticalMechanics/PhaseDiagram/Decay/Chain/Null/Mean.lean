module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Bump
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Slab
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Near

/-! An ordinary label at a point is its average over a small collar, item 5 of the survey: the
difference is a window in a slab whose potential is negligible beyond a plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner norm_corner_le point_apply abs_apply_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ε : ℝ} {u : Space} {L R : ℕ}

theorem bump_region (hε : 0 < ε) (hR : 1 ≤ R) (h2 : 2 / (R:ℝ) ≤ ε) {x : Site}
    (hx : x ∈ (bump ε u L R).support) : ‖point R x - u‖ ≤ 3 / 2 * ε := by
  classical
  rcases Finset.mem_union.mp (Finsupp.support_sub hx) with hx | hx
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]
    exact (norm_corner_le hR u).trans (by linarith)
  · have := collar_region hε u (sample_support hx).2
    rwa [mem_closedBall,dist_eq_norm] at this

theorem exists_bump_weight (hε : 0 < ε) (hL : 1 ≤ L) (u : Space) : ∃ B : ℝ, ∀ R : ℕ, 1 ≤ R →
    ((bump ε u L R).sum fun _ r => |r|) ≤ B := by
  classical
  obtain ⟨K,-,hK⟩ := exists_collar_bound hε u
  refine ⟨1 + 27 * L ^ 3 * K,fun R hR => ?_⟩
  have h1 := weight_sample hK hL hR
  set v : Site →₀ ℝ := Finsupp.single (corner R u) 1
  set w := sample R L fun x => collar ε (x - u)
  have h2 (a : Site →₀ ℝ) (ha : a.support ⊆ v.support ∪ w.support) :
      (a.sum fun _ r => |r|) = ∑ x ∈ v.support ∪ w.support, |a x| :=
    Finsupp.sum_of_support_subset _ ha _ fun _ _ => abs_zero
  have h3 : (v.sum fun _ r => |r|) = 1 := by simp [v]
  rw [h2 w Finset.subset_union_right] at h1
  rw [h2 v Finset.subset_union_left] at h3
  rw [bump,h2 (v - w) Finsupp.support_sub,← h3]
  refine le_trans ?_ (add_le_add le_rfl h1)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => by
    rw [Finsupp.sub_apply]
    exact abs_sub _ _

/-- Item 5 of the survey, the first step. -/
theorem collar_mean (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hb : Bounded i j ν)
    (hf : IsFree i j ν) : Mean i j ν := by
  intro W s L u ε hε hL hW ⟨a,ha⟩
  obtain ⟨b,hba⟩ : ∃ b : Fin 3, b ≠ a := exists_ne a
  have hL1 : 1 ≤ L := by
    have : (0:ℝ) < L := by linarith [norm_nonneg u]
    exact_mod_cast this
  obtain ⟨κ,Λ,C',hκ,h1⟩ := hW.spread
  obtain ⟨B,hB⟩ := exists_bump_weight hε hL1 u
  have hR0 : ∀ᶠ R : ℕ in atTop, 4 / ε ≤ (R:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have h2 : ∀ᶠ R : ℕ in atTop, 1 ≤ R ∧ 2 / (R:ℝ) ≤ ε / 2 := by
    filter_upwards [hR0,eventually_ge_atTop 1] with R hR hR1
    have hR' : (0:ℝ) < R := by exact_mod_cast hR1
    refine ⟨hR1,?_⟩
    rw [div_le_iff₀ hε] at hR
    rw [div_le_iff₀ hR']
    linarith
  have h3 := fun (η : ℝ) (hη : 0 < η) => wave_quiet h hij (slab_word hb (slab h hb))
    (v := bump ε u L) (a := a) (b := b) (c := u a) (d := u b + 7 / 4 * ε) (δ := 7 / 4 * ε)
    (D := ‖u‖ + 2 * ε) (B := B) hba.symm (by positivity) (by
      filter_upwards [h2] with R hR
      have hR' : (0:ℝ) < R := by exact_mod_cast hR.1
      refine ⟨hB R hR.1,fun x hx => ?_⟩
      have h4 := bump_region hε hR.1 (by linarith [hR.2]) hx
      have h5 (l : Fin 3) : |(x l : ℝ) - u l * R| ≤ 7 / 4 * ε * R := by
        have h6 := (abs_apply_le (point R x - u) l).trans h4
        rw [PiLp.sub_apply,point_apply,show (x l : ℝ) / R - u l = ((x l : ℝ) - u l * R) / R by
          field_simp,abs_div,Nat.abs_cast,div_le_iff₀ hR'] at h6
        exact h6.trans (mul_le_mul_of_nonneg_right (by linarith) hR'.le)
      refine ⟨(norm_site_le hR.1 x).trans ?_,h5 a,?_⟩
      · gcongr
        linarith [norm_le_norm_sub_add (point R x) u]
      · have := (abs_le.mp (h5 b)).2
        linarith)
    (fun Λ η hη => potential_bump h hij hf.newton hε hL (by linarith) Λ hη)
    W.length (κ := min κ (7 / 4 * ε)) (Λ := Λ) (C := C') (by positivity) (min_le_right _ _) hη
  refine Metric.tendsto_atTop.mpr fun η hη => ?_
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp ((h3 (η / 2) (half_pos hη)).and (h1.and h2))
  refine ⟨R₀,fun R hR => ?_⟩
  obtain ⟨h4,h5,h6,h7⟩ := hR₀ R hR
  have hR' : (0:ℝ) < R := by exact_mod_cast h6
  have h8 : read i j ν (.spot s u :: W) R - read i j ν (.wave s L (fun x => collar ε (x - u)) :: W) R =
      mean i j ν R (.wave s (bump ε u L R) :: W.map (Piece.atom R)) :=
    mean_wave_sub [] (W.map (Piece.atom R)) s _ _
  rw [Real.dist_eq,sub_zero,h8]
  refine lt_of_le_of_lt (h4 s _ (by simp) (h5.mono (min_le_left _ _) le_rfl)
    fun e he x hx => ?_) (half_lt_self hη)
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
  obtain ⟨p,hp,h9⟩ := region_near h6 hx
  have h10 := ha c hc p hp
  have h11 := (abs_apply_le (point R x - p) a).trans h9
  rw [PiLp.sub_apply,point_apply] at h11
  have h12 := abs_sub_le (u a) ((x a : ℝ) / R) (p a)
  have h13 : |(x a : ℝ) - u a * R| = |u a - (x a : ℝ) / R| * R := by
    rw [abs_sub_comm (u a),show (x a : ℝ) - u a * R = ((x a : ℝ) / R - u a) * R by field_simp,
      abs_mul,Nat.abs_cast]
  rw [h13]
  gcongr
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
