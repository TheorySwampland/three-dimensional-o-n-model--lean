module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Tint

/-! Extraction of a well by moving a magnetic point along one axis. This lets us
apply the matching bound before taking the signed well, where positivity is available. -/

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
  {n L : ℕ} {b : Fin n → Bool} {f : Fin N → ℝ} {g : Fin n → Fin N → ℝ}
  {p : Fin n → Space} {ε : ℝ} {a : Fin 3}

/-- The magnetic point approaches its target in the second limit. -/
theorem slide_limit (p : Space) (a : Fin 3) :
    Tendsto (fun z : ℝ × ℕ => slide p a z.1) near (𝓝 p) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact (near_fst.mono_right nhdsWithin_le_nhds).congr'
    (near_pos.mono fun z hz => by dsimp only; rw [norm_sub_rev,slide_norm p a hz.le])

/-- The fixed-radius well is bounded in the two limits. -/
theorem Context.test_tame (H : Context i j β ν) (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hg : Admissible i g (doubles b)) (hb : (doubles b).card ≤ 2) (hε : 0 < ε)
    (hp : ∀ k l, k ≠ l → 8 * ε < ‖p k - p l‖) (L : ℕ) (k : Fin n) :
    Tame (fun z => test i j ν f (position b g p) L z.2 (fun x => well ε (x - p k))) := by
  obtain ⟨C,hC,h1⟩ := H.test_price hf hg hb p
  obtain ⟨B,hB,h2⟩ := exists_well_weight
  have h3 := h1 (fun _ => ε/4) (ε/4) (fun _ => by positivity) (by positivity)
    (fun k l hkl => by linarith [hp k l hkl])
  refine Asymptotics.IsBigO.of_bound (B * ε * (C * (rate (5/4) false (ε/4) *
    ∏ l, rate (5/4) (b l) (ε/4)))) ?_
  filter_upwards [near_snd.eventually h3,near_snd.eventually (h2 ε true L (p k) hε)] with z h4 h5
  rw [Real.norm_eq_abs,norm_one,mul_one]
  refine (h4 L _ (fun l y hy => ?_)).trans (mul_le_mul_of_nonneg_right h5 ?_)
  · obtain ⟨h6,h7⟩ := well_region hε (p k) hy
    by_cases he : l = k
    · rw [he]
      constructor <;> linarith
    · have h8 := norm_sub_le_norm_sub_add_norm_sub (p l) y (p k)
      rw [norm_sub_rev (p l) y] at h8
      constructor <;> linarith [hp l k he]
  · exact mul_nonneg hC.le (mul_nonneg (rate_pos _ _ (by positivity)).le
      (Finset.prod_nonneg fun _ _ => (rate_pos _ _ (by positivity)).le))

/-- The scaled point and the coefficient read by the fixed signed well agree
after first sending the lattice radius and then the inverse distance to infinity. -/
theorem Context.extract (H : Context i j β ν) (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hg : Admissible i g (doubles b)) (hb : (doubles b).card ≤ 2) (hε : 0 < ε)
    (hp : ∀ k l, k ≠ l → 8 * ε < ‖p k - p l‖) (hL : ∀ k, ‖p k‖ + 2 * ε < L)
    (k : Fin n) (ha : ∀ l, l ≠ k → 8 * ε < |p k a - p l a|) :
    Tendsto (fun z : ℝ × ℕ => z.1 * mean i j ν z.2
      (leg f (corner z.2 (slide (p k) a z.1)) :: position b g p z.2) -
      test i j ν f (position b g p) L z.2 (fun x => well ε (x - p k))) near (𝓝 0) := by
  have hin : Function.Injective p := by
    intro l m he
    by_contra hlm
    have := hp l m hlm
    rw [he,sub_self,norm_zero] at this
    linarith
  let A (l : Fin n) (R : ℕ) := test i j ν f (position b g p) L R (fun x => well ε (x - p l))
  let U (δ : ℝ) := slide (p k) a δ
  have h1 : Tendsto (fun z : ℝ × ℕ => z.1 * (mean i j ν z.2
      (leg f (corner z.2 (U z.1)) :: position b g p z.2) -
      ∑ l, ‖U z.1 - p l‖⁻¹ * A l z.2)) near (𝓝 0) := by
    refine near_limit ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with δ hδ hδε
    have hδ0 : 0 < δ := hδ
    have hu : ‖p k - U δ‖ = δ := slide_norm (p k) a hδ0.le
    have ht := H.expand_low hf hg hb (p := p) (u := U δ) (a := a) (L := L)
      (by positivity : 0 < δ/16) (show 2 * (δ/16) ≤ δ/8 by linarith)
      (fun l m hlm => by linarith [hp l m hlm]) (fun l => by
        by_cases hl : l = k
        · rw [hl,norm_sub_rev,hu]
          linarith
        · linarith [hp k l (Ne.symm hl),norm_sub_le_norm_sub_add_norm_sub (p k) (U δ) (p l)])
      (fun l => by
        rw [show U δ a = p k a + δ by exact slide_self _ _ _]
        by_cases hl : l = k
        · rw [hl,add_sub_cancel_left,abs_of_pos hδ0]
          linarith
        · have h := abs_sub_le (p k a) (p k a + δ) (p l a)
          rw [sub_add_cancel_left,abs_neg,abs_of_pos hδ0] at h
          linarith [ha l hl]) (fun l => by linarith [hL l])
    have ht' := tendsto_finsetSum Finset.univ fun l _ =>
      (H.well_change hf (position_table hg hin) (by positivity : 0 < δ/16)
        (by linarith) (hL l) (fun m => by
          by_cases hm : m = l
          · exact .inl (by rw [hm])
          · exact .inr (by linarith [hp m l hm]))).const_mul ‖U δ - p l‖⁻¹
    have ht'' := (ht.add ht').const_mul δ
    simp only [mul_zero,Finset.sum_const_zero,add_zero,mul_sub,Finset.sum_sub_distrib] at ht''
    refine ht''.congr fun R => ?_
    dsimp only [A]
    ring
  have h2 : Tendsto (fun z : ℝ × ℕ => ∑ l ∈ Finset.univ.erase k,
      (z.1 * ‖U z.1 - p l‖⁻¹) * A l z.2) near (𝓝 0) := by
    have h3 (l) (hl : l ∈ Finset.univ.erase k) :
        Tendsto (fun z : ℝ × ℕ => (z.1 * ‖U z.1 - p l‖⁻¹) * A l z.2) near (𝓝 0) := by
      have h4 : ‖p k - p l‖ ≠ 0 := norm_ne_zero_iff.mpr
        (sub_ne_zero.mpr (hin.ne (Finset.ne_of_mem_erase hl).symm))
      have h5 := (near_fst.mono_right nhdsWithin_le_nhds).mul
        (((slide_limit (p k) a).sub_const (p l)).norm.inv₀ h4)
      rw [zero_mul] at h5
      exact small_mul h5 (H.test_tame hf hg hb hε hp L l)
    simpa using tendsto_finsetSum _ h3
  have ht := h1.add h2
  rw [zero_add] at ht
  refine ht.congr' (near_pos.mono fun z hz => ?_)
  rw [mul_sub,Finset.mul_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [← mul_assoc]
  rw [show ‖U z.1 - p k‖ = z.1 by rw [norm_sub_rev]; exact slide_norm _ _ hz.le,
    mul_inv_cancel₀ hz.ne',one_mul]
  dsimp only [A]
  ring



end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
