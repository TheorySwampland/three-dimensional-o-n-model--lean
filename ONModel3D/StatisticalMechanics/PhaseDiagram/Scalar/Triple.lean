module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Counting the middle edge of triples of red anchors, as in
continuity/scalar-phase/README.md, §5.3. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory
open scoped Topology

private theorem cyclic_sum (W : Finset Site) (d : Site → Site → Site → ℝ) :
    (∑ x ∈ W, ∑ y ∈ W, ∑ z ∈ W, d y z x) =
      ∑ x ∈ W, ∑ y ∈ W, ∑ z ∈ W, d x y z := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_comm

private theorem triple_count (W A : Finset Site) (ha : A ⊆ W)
    (d : Site → Site → Site → ℝ) (hd : ∀ x y z, 0 ≤ d x y z)
    (hc : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      1 ≤ d z x y + d x y z + d y z x)
    {s : ℝ} (hs : 2 ≤ s) (hn : 2*s ≤ A.card) :
    s^3 ≤ 3 * ∑ x ∈ W, ∑ y ∈ W, ∑ z ∈ W, d x y z := by
  have h0 : 0 ≤ s := by linarith
  let g (x y z : Site) := d z x y + d x y z + d y z x
  have hg (x y z) : 0 ≤ g x y z := add_nonneg (add_nonneg (hd ..) (hd ..)) (hd ..)
  calc
    s^3 ≤ ∑ x ∈ A, ∑ y ∈ A.erase x, ∑ _z ∈ (A.erase x).erase y, (1:ℝ) := by
      have h1 (x y : Site) : s ≤ (((A.erase x).erase y).card : ℝ) := by
        have h : A.card ≤ ((A.erase x).erase y).card + 2 := by
          have h₁ : A.card - 1 ≤ (A.erase x).card := Finset.pred_card_le_card_erase
          have h₂ : (A.erase x).card - 1 ≤ ((A.erase x).erase y).card :=
            Finset.pred_card_le_card_erase
          omega
        have ht : (A.card:ℝ) ≤ ((A.erase x).erase y).card + 2 := by exact_mod_cast h
        linarith
      have h2 (x : Site) : s ≤ ((A.erase x).card : ℝ) :=
        (h1 x x).trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset ..)))
      have hn' : s ≤ (A.card:ℝ) := by linarith
      calc
        _ ≤ ∑ _x ∈ A, s*s := by
          rw [Finset.sum_const,nsmul_eq_mul,show s^3 = s*(s*s) by ring]
          exact mul_le_mul_of_nonneg_right hn' (by positivity)
        _ ≤ _ := by
          refine Finset.sum_le_sum fun x _ => ?_
          calc
            _ ≤ ∑ _y ∈ A.erase x, s := by
              rw [Finset.sum_const,nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (h2 x) h0
            _ ≤ _ := Finset.sum_le_sum fun y _ => by simpa using h1 x y
    _ ≤ ∑ x ∈ A, ∑ y ∈ A.erase x, ∑ z ∈ (A.erase x).erase y, g x y z := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
        Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hyx,hy⟩ := Finset.mem_erase.mp hy
      obtain ⟨hzy,hz⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzx,hz⟩ := Finset.mem_erase.mp hz
      exact hc x hx y hy z hz hyx.symm hzx.symm hzy.symm
    _ ≤ ∑ x ∈ W, ∑ y ∈ W, ∑ z ∈ W, g x y z := by
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg ha
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg ..))
      refine Finset.sum_le_sum fun x _ => ?_
      have hsub := (Finset.erase_subset x A).trans ha
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => hg ..))
      exact Finset.sum_le_sum fun _ _ =>
        Finset.sum_le_sum_of_subset_of_nonneg ((Finset.erase_subset ..).trans hsub)
          fun _ _ _ => hg ..
    _ = _ := by
      simp only [g, Finset.sum_add_distrib]
      rw [cyclic_sum W (fun x y z => d y z x), cyclic_sum W d]
      ring

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Site → Set Ω) (D : Site → Site → Site → Set Ω)
    (hB : ∀ z, MeasurableSet (B z)) (hD : ∀ z x y, MeasurableSet (D z x y))
    {p : ℝ} (hp : ∀ z, μ.real (B z) = p)
    (hc : ∀ᵐ ω ∂μ, ∀ x y z : Site, x ≠ y → x ≠ z → y ≠ z →
      ω ∈ B x → ω ∈ B y → ω ∈ B z →
      ω ∈ D z x y ∨ ω ∈ D x y z ∨ ω ∈ D y z x)

include hB hp in
private theorem many_marks (W : Finset Site) (hw : 0 < (W.card:ℝ))
    {n : Ω → ℝ} (hn : ∀ ω, n ω = ∑ x ∈ W, (B x).indicator 1 ω) :
    MeasurableSet {ω | p * W.card / 2 ≤ n ω} ∧
      p / 2 ≤ μ.real {ω | p * W.card / 2 ≤ n ω} := by
  let A := {ω | p * W.card / 2 ≤ n ω}
  have hs : MeasurableSet A := by
    refine measurableSet_le measurable_const ?_
    rw [funext hn]
    exact Finset.measurable_fun_sum W fun i _ => measurable_const.indicator (hB i)
  have hi (i : Site) : Integrable ((B i).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator (hB i)
  have hi' : Integrable n μ := by
    rw [funext hn]
    exact integrable_finsetSum _ fun i _ => hi i
  have he : (∫ ω, n ω ∂μ) = W.card * p := by
    rw [funext hn, integral_finsetSum _ (fun i _ => hi i)]
    simp only [integral_indicator_one (hB _), hp, Finset.sum_const, nsmul_eq_mul]
  have hj : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hs
  have h := integral_mono hi' ((integrable_const (p * W.card / 2)).add
    (hj.const_mul (W.card:ℝ))) (fun ω => by
      by_cases ha : ω ∈ A
      · simp only [Pi.add_apply, Set.indicator_of_mem ha, Pi.one_apply, mul_one]
        have hn' : n ω ≤ W.card := by
          rw [hn]
          simpa using Finset.sum_le_sum (s := W) (fun i _ =>
            (show (B i).indicator (1 : Ω → ℝ) ω ≤ 1 by
              by_cases ht : ω ∈ B i <;> simp [ht]))
        have hp0 : 0 ≤ p := (hp 0) ▸ measureReal_nonneg
        exact hn'.trans (le_add_of_nonneg_left (by positivity))
      · simp only [Pi.add_apply, Set.indicator_of_notMem ha, mul_zero, add_zero]
        exact le_of_not_ge ha)
  simp only [Pi.add_apply] at h
  rw [he, integral_add (integrable_const _) (hj.const_mul _), integral_const_mul,
    integral_indicator_one hs, integral_const, probReal_univ, one_smul] at h
  refine ⟨hs, le_of_mul_le_mul_left ?_ hw⟩
  change (W.card:ℝ) * (p / 2) ≤ W.card * μ.real A
  linarith

include hB hD hp hc in
private theorem triple_lower (W : Finset Site) (hw : 0 < (W.card:ℝ))
    (hs : 2 ≤ p * W.card / 4) :
    (p * W.card / 4)^3 * (p / 2) ≤
      3 * ∑ z ∈ W, ∑ x ∈ W, ∑ y ∈ W, μ.real (D z x y) := by
  classical
  let A (ω : Ω) := W.filter fun x => ω ∈ B x
  have hn (ω : Ω) : ((A ω).card:ℝ) = ∑ x ∈ W, (B x).indicator 1 ω := by
    simp [A, Set.indicator]
  obtain ⟨hs',hp'⟩ := many_marks μ B hB hp W hw hn
  let E := {ω | p * W.card / 2 ≤ ((A ω).card:ℝ)}
  let d (x y z : Site) : Ω → ℝ := (D x y z).indicator 1
  have hi (x y z : Site) : Integrable (d x y z) μ :=
    (integrable_const (1:ℝ)).indicator (hD x y z)
  have hi' (x y : Site) : Integrable (fun ω => ∑ z ∈ W, d x y z ω) μ :=
    integrable_finsetSum _ fun z _ => hi x y z
  have hi'' (x : Site) : Integrable (fun ω => ∑ y ∈ W, ∑ z ∈ W, d x y z ω) μ :=
    integrable_finsetSum _ fun y _ => hi' x y
  have h0 : 0 ≤ p * W.card / 4 := by linarith
  refine (mul_le_mul_of_nonneg_left hp' (pow_nonneg h0 3)).trans ?_
  rw [← integral_indicator_one (μ := μ) hs', ← integral_const_mul]
  calc
    _ ≤ ∫ ω, 3 * (∑ x ∈ W, ∑ y ∈ W, ∑ z ∈ W, d x y z ω) ∂μ := by
      refine integral_mono_ae (((integrable_const (1:ℝ)).indicator hs').const_mul _)
        ((integrable_finsetSum _ fun x _ => hi'' x).const_mul _) ?_
      filter_upwards [hc] with ω hω
      have hd0 (x y z : Site) : 0 ≤ d x y z ω :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      by_cases he : ω ∈ E
      · rw [Set.indicator_of_mem he, Pi.one_apply, mul_one]
        apply triple_count W (A ω) (Finset.filter_subset ..)
          (fun x y z => d x y z ω) hd0 _ hs
        · exact le_trans (by linarith : 2 * (p * W.card / 4) ≤ p * W.card / 2) he
        intro x hx y hy z hz hxy hxz hyz
        have h1 := hω x y z hxy hxz hyz (Finset.mem_filter.mp hx).2
          (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
        have h2 (a b c : Site) (hm : ω ∈ D a b c) : d a b c ω = 1 := by simp [d,hm]
        rcases h1 with h1 | h1 | h1 <;>
          linarith only [h2 _ _ _ h1, hd0 x y z, hd0 y z x, hd0 z x y]
      · rw [Set.indicator_of_notMem he, mul_zero]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hd0 ..)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun x _ => hi'' x)]
      simp_rw [integral_finsetSum _ (fun y _ => hi' _ y),
        integral_finsetSum _ (fun z _ => hi _ _ z), d, integral_indicator_one (hD _ _ _)]

include hB hD hp hc in
theorem triple_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ l : ℕ, (∑ z ∈ box l, ∑ x ∈ box l, ∑ y ∈ box l, μ.real (D z x y)) ≤
      ((box l).card:ℝ) * ((box (2*l)).card:ℝ)^2 * u (2*l)) :
    p = 0 := by
  have hp0 : 0 ≤ p := (hp 0) ▸ measureReal_nonneg
  by_contra hp'
  have hp1 : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp')
  let c : ℝ := (p/4)^3 * (p/2) / (3*8^2)
  have hcp : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun l : ℕ => 2*l) atTop atTop :=
    tendsto_atTop_mono (fun _ => by dsimp; omega) tendsto_id
  have hv : Tendsto (fun l : ℕ => ((box l).card:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop_mono _ tendsto_id
    intro l
    rw [Pressure.box_card]
    exact le_trans (by dsimp; omega : id l ≤ 2*l+1) (Nat.le_self_pow (by decide) _)
  obtain ⟨l,hl,hc'⟩ := ((hv.eventually_ge_atTop (8 / p)).and
    ((hu.comp ht).eventually (gt_mem_nhds hcp))).exists
  have hlarge : 8 ≤ ((box l).card:ℝ) * p := (div_le_iff₀ hp1).mp hl
  have hw : 0 < ((box l).card:ℝ) := by rw [Pressure.box_card]; positivity
  have hw' : 0 < ((box (2*l)).card:ℝ) := by rw [Pressure.box_card]; positivity
  have hd : ((box (2*l)).card:ℝ) ≤ 8 * ((box l).card:ℝ) := by
    rw [Pressure.box_card, Pressure.box_card]
    push_cast
    rw [show (8:ℝ) = 2^3 by norm_num, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hlo := triple_lower μ B D hB hD hp hc (box l) hw (by linarith)
  refine (not_lt_of_ge hlo) ?_
  calc
    _ ≤ 3 * (((box l).card:ℝ) * ((box (2*l)).card:ℝ)^2 * u (2*l)) :=
      mul_le_mul_of_nonneg_left (h l) (by norm_num)
    _ < 3 * (((box l).card:ℝ) * ((box (2*l)).card:ℝ)^2 * c) := by
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hc' (by positivity)) (by norm_num)
    _ ≤ 3 * (((box l).card:ℝ) * (8 * ((box l).card:ℝ))^2 * c) := by gcongr
    _ = _ := by unfold c; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
