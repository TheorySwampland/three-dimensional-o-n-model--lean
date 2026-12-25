module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Base
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Seat

/-! The words with at most two double labels at points in general position,
nullcone/diagram.md, "只读低阶系数". Ordinary labels alone are paired by the Newton kernel,
and every double label may be replaced by `α / 2` times two ordinary labels at the cost of a
factor two altogether. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Filter MeasureTheory Set Function
open scoped Topology
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_empty)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}
  {f : Fin n → Fin N → ℝ} {p : Fin n → Space}

/-- The weight of a pair: the product of the directions times the Newton kernel. -/
def edge (i : Fin N) (f : Fin n → Fin N → ℝ) (p : Fin n → Space) (k l : Fin n) : ℝ :=
  skew i (f k) (f l) * ‖p k - p l‖⁻¹

theorem edge_comm (k l : Fin n) : edge i f p k l = edge i f p l k := by
  rw [edge, edge, skew_comm, norm_sub_rev]

theorem edge_nonneg (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) (k l : Fin n) :
    0 ≤ edge i f p k l :=
  mul_nonneg (skew_bounds (hf k) (hf l)).1 (inv_nonneg.mpr (norm_nonneg _))

theorem word_empty (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) : word i j ν R f x ∅ ∅ = 1 := by
  simp [word, read]

/-- Ordinary labels at points in general position. -/
theorem tendsto_word (hL : Low i j ν) (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1)
    (hp : Apart p) (s : Finset (Fin n)) :
    Tendsto (fun R => word i j ν R f (fun l => corner R (p l)) s ∅) atTop
      (𝓝 (pairSum (edge i f p) s)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · simp only [word_empty, pairSum_empty]
      exact tendsto_const_nhds
    have h1 := hL.pull n f p s ∅ k hf (by simp) hp (Finset.empty_subset _) (by simp)
      (by simpa using hk)
    have h2 : Tendsto (fun R => pulled i j ν R f p (fun l => corner R (p l)) s ∅ k) atTop
        (𝓝 (pairSum (edge i f p) s)) := by
      rw [pairSum_expand edge_comm s hk]
      simp only [pulled, Finset.sdiff_empty, Finset.sum_empty, mul_zero, add_zero]
      exact tendsto_finsetSum _ fun l hl => (ih _ ((Finset.erase_subset _ _).trans_ssubset
        (Finset.erase_ssubset hk))).const_mul _
    simpa using h1.add h2

/-- The factor for the replacement of `d` double labels. -/
def share (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => α / 2
  | _ => α ^ 2 / 2

/-- Words with at most two double labels at points in general position. -/
theorem word_upper (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hL : Low i j ν)
    (hP : Chain.Pinch i j ν) (hα : Chain.Positive i j ν)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) (hp : Apart p) (s D : Finset (Fin n))
    (hD : D ⊆ s) (hc : D.card ≤ 2) (hu : ∀ l ∈ D, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 = 1) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ R : ℕ in atTop, word i j ν R f (fun l => corner R (p l)) s D ≤
      share (Chain.coefficient i j ν R) D.card * seatSum (edge i f p) s D + η := by
  induction s using Finset.strongInductionOn generalizing D η with
  | _ s ih =>
  obtain ⟨a, b, ha, hab⟩ := hα
  have hb : 0 < b := by
    obtain ⟨R, hR⟩ := hab.exists
    linarith [hR.1, hR.2]
  have he := edge_nonneg (p := p) hf
  rcases (s \ D).eq_empty_or_nonempty with hs | ⟨k, hk⟩
  · have hsD : s = D := (Finset.sdiff_eq_empty_iff_subset.mp hs).antisymm hD
    subst hsD
    obtain h0 | h0 | h0 : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    · obtain rfl := Finset.card_eq_zero.mp h0
      refine .of_forall fun R => ?_
      rw [word_empty, Finset.card_empty, share, seatSum_single edge_comm, pairSum_empty]
      linarith
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h0
      filter_upwards [hab] with R hR
      rw [word, read_one h hij _ (hu v (Finset.mem_singleton_self v)), zero_div,
        Finset.card_singleton, share]
      exact add_nonneg (mul_nonneg (by linarith [hR.1]) (seatSum_nonneg he _ _)) hη.le
    · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp h0
      have hpq : p v ≠ p w := fun h' => hp v w hvw 0 (by rw [h'])
      filter_upwards [word_two h hij hP p hvw hpq hu hη] with R hR
      refine hR.trans_eq ?_
      have hw : w ∉ ({v} : Finset (Fin n)) := by simpa using hvw.symm
      have h1 : ({v, w} : Finset (Fin n)).erase v = {w} := by
        rw [Finset.erase_insert]
        simpa using hvw
      have h2 : ({v, w} : Finset (Fin n)).erase w = {v} := by
        rw [Finset.pair_comm, Finset.erase_insert hw]
      have h3 (k : Fin n) : edge i f p k k = 0 := by simp [edge]
      rw [h0, show share (Chain.coefficient i j ν R) 2 = Chain.coefficient i j ν R ^ 2 / 2 from rfl,
        seatSum_pair edge_comm _ hvw, Finset.sum_pair hvw, h1, h2,
        Finset.sum_singleton, Finset.sum_singleton, h3, h3,
        pairSum_expand edge_comm _ (Finset.mem_insert_self v {w}), h1, Finset.sum_singleton,
        show ({w} : Finset (Fin n)).erase w = ∅ by simp,
        show ({v} : Finset (Fin n)).erase v = ∅ by simp, pairSum_empty, edge_comm w v]
      simp only [edge]
      ring
  -- the contraction of an ordinary label
  obtain ⟨hks, hkD⟩ := Finset.mem_sdiff.mp hk
  let A := ∑ l ∈ (s \ D).erase k, edge i f p k l
  let B := ∑ l ∈ D, edge i f p k l
  have hA : 0 ≤ A := Finset.sum_nonneg fun l _ => he k l
  have hB : 0 ≤ B := Finset.sum_nonneg fun l _ => he k l
  have hδ : 0 < η / (2 * (A + b * B + 1)) := by positivity
  have h1 : ∀ᶠ R : ℕ in atTop, ∀ l ∈ (s \ D).erase k,
      word i j ν R f (fun l => corner R (p l)) ((s.erase k).erase l) D ≤
        share (Chain.coefficient i j ν R) D.card * seatSum (edge i f p) ((s.erase k).erase l) D +
          η / (2 * (A + b * B + 1)) := by
    refine (Finset.eventually_all _).mpr fun l hl => ?_
    obtain ⟨hlk, hl⟩ := Finset.mem_erase.mp hl
    obtain ⟨hls, hlD⟩ := Finset.mem_sdiff.mp hl
    exact ih _ ((Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hks)) D
      (fun m hm => Finset.mem_erase.mpr ⟨fun h' : m = l => hlD (h' ▸ hm),
        Finset.mem_erase.mpr ⟨fun h' : m = k => hkD (h' ▸ hm), hD hm⟩⟩) hc hu hδ
  have h2 : ∀ᶠ R : ℕ in atTop, ∀ l ∈ D,
      word i j ν R f (fun l => corner R (p l)) (s.erase k) (D.erase l) ≤
        share (Chain.coefficient i j ν R) (D.card - 1) *
          seatSum (edge i f p) (s.erase k) (D.erase l) + η / (2 * (A + b * B + 1)) := by
    refine (Finset.eventually_all _).mpr fun l hl => ?_
    have h3 := ih _ (Finset.erase_ssubset hks) (D.erase l) (fun m hm => Finset.mem_erase.mpr
      ⟨fun h' : m = k => hkD (h' ▸ Finset.mem_of_mem_erase hm), hD (Finset.mem_of_mem_erase hm)⟩)
        ((Finset.card_erase_le).trans hc) (fun m hm => hu m (Finset.mem_of_mem_erase hm)) hδ
    rwa [Finset.card_erase_of_mem hl] at h3
  have h3 := (Metric.tendsto_nhds.mp (hL.pull n f p s D k hf hu hp hD hc hk)) (η / 2) (half_pos hη)
  filter_upwards [h1, h2, h3, hab] with R h1 h2 h3 hR
  rw [dist_zero_right, Real.norm_eq_abs] at h3
  have h4 := (abs_lt.mp h3).2
  set α := Chain.coefficient i j ν R
  have hα0 : 0 ≤ α := ha.le.trans hR.1
  set δ := η / (2 * (A + b * B + 1)) with hδd
  have h5 : pulled i j ν R f p (fun l => corner R (p l)) s D k ≤
      share α D.card * seatSum (edge i f p) s D + (A + α * B) * δ := by
    have e1 : ∑ l ∈ (s \ D).erase k, skew i (f k) (f l) * ‖p k - p l‖⁻¹ *
        word i j ν R f (fun l => corner R (p l)) ((s.erase k).erase l) D ≤
          share α D.card * ∑ l ∈ (s \ D).erase k, edge i f p k l *
            seatSum (edge i f p) ((s.erase k).erase l) D + A * δ := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l hl => ?_
      refine (mul_le_mul_of_nonneg_left (h1 l hl) (he k l)).trans_eq ?_
      ring
    have e2 : ∑ l ∈ D, skew i (f k) (f l) * ‖p k - p l‖⁻¹ *
        word i j ν R f (fun l => corner R (p l)) (s.erase k) (D.erase l) ≤
          share α (D.card - 1) * ∑ l ∈ D, edge i f p k l *
            seatSum (edge i f p) (s.erase k) (D.erase l) + B * δ := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l hl => ?_
      refine (mul_le_mul_of_nonneg_left (h2 l hl) (he k l)).trans_eq ?_
      ring
    set S := ∑ l ∈ D, edge i f p k l * seatSum (edge i f p) (s.erase k) (D.erase l) with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => mul_nonneg (he k l) (seatSum_nonneg he _ _)
    have e3 : α * (share α (D.card - 1) * S) ≤ share α D.card * (2 * S) := by
      rcases D.eq_empty_or_nonempty with rfl | hDn
      · simp [hS]
      obtain h0 | h0 : D.card = 1 ∨ D.card = 2 := by
        have := hDn.card_pos
        omega
      · rw [h0]
        simp only [share]
        exact le_of_eq (by ring)
      · rw [h0]
        simp only [share]
        nlinarith [mul_nonneg (sq_nonneg α) hS0]
    rw [seatSum_pull edge_comm hD hk, pulled, mul_add]
    have e4 := mul_le_mul_of_nonneg_left e2 hα0
    rw [mul_add] at e4
    linarith
  have h6 : (A + α * B) * δ ≤ η / 2 := by
    rw [hδd, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    have := mul_le_mul_of_nonneg_right hR.2 hB
    nlinarith
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
