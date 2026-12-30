module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Count.Failure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Apart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Mesh
import Mathlib.Tactic.Linarith

/-! The probability that one of the finitely many tests fails, in every
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

variable {β : ℝ}

open Finset MeasureTheory Scale StatisticalMechanics

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site} {c : Site} {m : ℕ}

private theorem union_bound {κ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (I : Finset κ) (F : κ → Set Ω) {p : ℝ}
    (h : ∀ i ∈ I, P.real (F i) ≤ p) : P.real (⋃ i ∈ I, F i) ≤ I.card * p :=
  (measureReal_biUnion_finset_le I F).trans
    ((sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))

/-- Number of distances and levels in the tests. -/
def volume := ((⌈1/t.fineness⌉₊ + t.J + 2 : ℕ) : ℝ)

theorem levels_le : (((range (t.f+1)).card : ℕ) : ℝ) ≤ t.volume := by
  rw [card_range]
  have := t.stop.index
  exact Nat.cast_le.mpr (by omega)

theorem tests_le : ((t.tests t.fineness).card : ℝ) ≤ t.volume :=
  Nat.cast_le.mpr (t.tests_card _)

theorem volume_pos : 0 < t.volume := Nat.cast_pos.mpr (by omega)

theorem single_failure (ω : t.Ω U) (hB : ((t.B U).card : ℝ) ≤ N^3)
    (hm : 2 * (m:ℝ) ≤ N^(tolerance t.α / 4)) :
    (t.exits U).real {z | ¬ ∀ u ≤ t.f, ∀ x ∈ t.tests t.fineness, ∀ b : ↥(t.B U),
      ((t.nearby ω z u b x).card : ℝ) ≤ N^(tolerance t.α / 4) * (1 + t.crowd u x)} ≤
      t.volume^2 * N^3 * (250/N^(tolerance t.α / 4))^m := by
  classical
  have hl : 0 < N^(tolerance t.α / 4) := Real.rpow_pos_of_pos t.size.base _
  let I := range (t.f+1) ×ˢ (t.tests t.fineness ×ˢ (univ : Finset ↥(t.B U)))
  let F (p : ℕ × ℝ × ↥(t.B U)) : Set (t.Stops U) :=
    {z | N^(tolerance t.α / 4) * (1 + t.crowd p.1 p.2.1) < ((t.nearby ω z p.1 p.2.2 p.2.1).card : ℝ)}
  have hsub : {z | ¬ ∀ u ≤ t.f, ∀ x ∈ t.tests t.fineness, ∀ b : ↥(t.B U),
      ((t.nearby ω z u b x).card : ℝ) ≤ N^(tolerance t.α / 4) * (1 + t.crowd u x)} ⊆
      ⋃ p ∈ I, F p := by
    intro z hz
    have hz' : ¬ ∀ u ≤ t.f, ∀ x ∈ t.tests t.fineness, ∀ b : ↥(t.B U),
      ((t.nearby ω z u b x).card : ℝ) ≤ N^(tolerance t.α / 4) * (1 + t.crowd u x) := hz
    push Not at hz'
    obtain ⟨u,hu,x,hx,b,hb⟩ := hz'
    exact Set.mem_iUnion₂.mpr ⟨(u,x,b),mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_product.mpr ⟨hx,mem_univ b⟩⟩,hb⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((union_bound I F fun p hp =>
    t.single_tail ω (Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hp).1)) p.2.2 p.2.1 hl hm).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [card_product,card_product,card_univ,Fintype.card_coe]
  push_cast
  have h₁ := mul_le_mul t.levels_le (mul_le_mul t.tests_le hB (Nat.cast_nonneg _) t.volume_pos.le)
    (by positivity) t.volume_pos.le
  refine h₁.trans_eq ?_
  ring

theorem pair_failure (ω : t.Ω U) (hB : ((t.B U).card : ℝ) ≤ N^3)
    (hm : 8 * (m:ℝ) * t.degree ≤ N^(tolerance t.α / 2)) :
    (t.exits U).real {z | ¬ ∀ u ≤ t.f, ∀ v ≤ t.f, ∀ j ≤ t.f, ∀ x ∈ t.tests t.fineness,
      x ≤ t.height j → ∀ b : ↥(t.B U), (∀ c, (t.nearby ω z u c x).card ≤ t.degree ∧
        (t.nearby ω z v c x).card ≤ t.degree) →
        ((t.pairs ω z u v b (t.height j) x).card : ℝ) ≤
          N^(tolerance t.α / 2) * (1 + t.crowd u (t.height j) * t.crowd v x)} ≤
      t.volume^4 * N^3 * (31250/N^(tolerance t.α / 2))^m := by
  classical
  have hl : 0 < N^(tolerance t.α / 2) := Real.rpow_pos_of_pos t.size.base _
  let L := range (t.f+1)
  let I := L ×ˢ (L ×ˢ (L ×ˢ (t.tests t.fineness ×ˢ (univ : Finset ↥(t.B U)))))
  let F (p : ℕ × ℕ × ℕ × ℝ × ↥(t.B U)) : Set (t.Stops U) :=
    {z | p.2.2.2.1 ≤ t.height p.2.2.1 ∧
      N^(tolerance t.α / 2) * (1 + t.crowd p.1 (t.height p.2.2.1) * t.crowd p.2.1 p.2.2.2.1) <
        ((t.pairs ω z p.1 p.2.1 p.2.2.2.2 (t.height p.2.2.1) p.2.2.2.1).card : ℝ) ∧
      ∀ c, (t.nearby ω z p.1 c p.2.2.2.1).card ≤ t.degree ∧
        (t.nearby ω z p.2.1 c p.2.2.2.1).card ≤ t.degree}
  have hF (p) (hp : p ∈ I) : (t.exits U).real (F p) ≤ (31250/N^(tolerance t.α / 2))^m := by
    obtain ⟨hu,hp⟩ := mem_product.mp hp
    obtain ⟨hv,-⟩ := mem_product.mp hp
    by_cases hx : p.2.2.2.1 ≤ t.height p.2.2.1
    · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
        (t.pair_tail ω (Nat.lt_succ_iff.mp (mem_range.mp hu))
          (Nat.lt_succ_iff.mp (mem_range.mp hv)) p.2.2.2.2 hx hl hm)
      exact fun z hz => hz.2
    · have he : F p = ∅ := Set.eq_empty_of_forall_notMem fun z hz => hx hz.1
      rw [he,measureReal_empty]
      positivity
  refine (measureReal_mono (s₂ := ⋃ p ∈ I, F p) (fun z hz => ?_) (measure_ne_top _ _)).trans
    ((union_bound I F hF).trans ?_)
  · rw [Set.mem_ofPred_eq] at hz
    push Not at hz
    obtain ⟨u,hu,v,hv,j,hj,x,hx,hxj,b,hd,hb⟩ := hz
    have hr {l : ℕ} (h : l ≤ t.f) : l ∈ L := mem_range.mpr (by omega)
    exact Set.mem_iUnion₂.mpr ⟨(u,v,j,x,b),mem_product.mpr ⟨hr hu,mem_product.mpr ⟨hr hv,
      mem_product.mpr ⟨hr hj,mem_product.mpr ⟨hx,mem_univ b⟩⟩⟩⟩,hxj,hb,hd⟩
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [card_product,card_product,card_product,card_product,card_univ,Fintype.card_coe]
  push_cast
  have hv := t.volume_pos.le
  have hL : ((L.card : ℕ) : ℝ) ≤ t.volume := t.levels_le
  have h₁ := mul_le_mul hL (mul_le_mul hL (mul_le_mul hL (mul_le_mul t.tests_le hB
    (Nat.cast_nonneg _) hv) (by positivity) hv) (by positivity) hv) (by positivity) hv
  refine h₁.trans_eq ?_
  ring

theorem close_failure (ω : t.Ω U) (hU : U ⊆ move c (box (2*R))) (hs : step t.J ≤ tolerance t.α) :
    (t.exits U).real {z | ¬ ∀ u ≤ t.f, ∀ v ≤ t.f,
      |t.height u - t.height v| ≤ separation t.α → ¬ t.Close ω z u v} ≤
      t.volume^2 * (42875 * N^(-(margin t.α / 2))) := by
  classical
  let L := range (t.f+1)
  let F (p : ℕ × ℕ) : Set (t.Stops U) :=
    {z | |t.height p.1 - t.height p.2| ≤ separation t.α ∧ t.Close ω z p.1 p.2}
  have hc : 0 ≤ 42875 * N^(-(margin t.α / 2)) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg t.size.base.le _)
  have hF (p) (hp : p ∈ L ×ˢ L) : (t.exits U).real (F p) ≤ 42875 * N^(-(margin t.α / 2)) := by
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    by_cases hd : |t.height p.1 - t.height p.2| ≤ separation t.α
    · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
        (t.close_tail ω hU hs (Nat.lt_succ_iff.mp (mem_range.mp hu))
          (Nat.lt_succ_iff.mp (mem_range.mp hv)) hd)
      exact fun z hz => hz.2
    · have he : F p = ∅ := Set.eq_empty_of_forall_notMem fun z hz => hd hz.1
      rw [he,measureReal_empty]
      exact hc
  refine (measureReal_mono (s₂ := ⋃ p ∈ L ×ˢ L, F p) (fun z hz => ?_) (measure_ne_top _ _)).trans
    ((union_bound _ F hF).trans ?_)
  · rw [Set.mem_ofPred_eq] at hz
    push Not at hz
    obtain ⟨u,hu,v,hv,hd,hz⟩ := hz
    exact Set.mem_iUnion₂.mpr ⟨(u,v),mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (by omega)⟩,hd,hz⟩
  refine mul_le_mul_of_nonneg_right ?_ hc
  rw [card_product,sq]
  push_cast
  exact mul_le_mul t.levels_le t.levels_le (Nat.cast_nonneg _) t.volume_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
