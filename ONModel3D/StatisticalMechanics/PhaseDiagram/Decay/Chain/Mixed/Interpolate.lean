module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Edge

/-! The matching estimate at the distinguished seat passes to the boundary law.
The comparison involves nonnegative matching weights, but the testing window may be signed. -/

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
  {n R : ℕ} {f g : Fin N → ℝ} {B : ℝ} {D : Finset (Fin (n+1))}
  {v w : Fin n → Fin N → ℝ}

open Selector.Circle (seats matchings)

/-- A first magnetic direction followed by an ordered family of directions. -/
def start (f : Fin N → ℝ) (v : Fin n → Fin N → ℝ) : Fin (n+1) → Fin N → ℝ :=
  Fin.cons f v

theorem start_good (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hv : ∀ k, ∑ a ∈ Finset.univ.erase i, v k a ^ 2 ≤ 1) :
    ∀ k, ∑ a ∈ Finset.univ.erase i, start f v k a ^ 2 ≤ 1 :=
  fun k => Fin.cases (by simpa [start] using hf) (fun k => by simpa [start] using hv k) k

theorem seat_error {σ : Equiv.Perm (Fin (n+1) ×ₗ Bool)}
    (hσ : σ ∈ matchings (seats Finset.univ D)) (hD : 0 ∉ D)
    (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1) (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1)
    (hB : 0 ≤ B) (hv : ∀ k, ∑ a ∈ Finset.univ.erase i, v k a ^ 2 ≤ 1)
    (hw : ∀ k, ∑ a ∈ Finset.univ.erase i, w k a ^ 2 ≤ 1)
    (hr : ∀ k, (v k = g ∨ v k = -g) ∨ (1 ≤ B ∧ k.succ ∉ D ∧ w k = -g ∧ ∀ l, l ≠ k → v l = w l)) :
    |links i σ (fun p => start f v (ofLex p).1) -
      ((1 - ratio i f g) * links i σ (fun p => start g v (ofLex p).1) +
        ratio i f g * links i σ (fun p => start (-g) v (ofLex p).1))| ≤
      B * links i σ (fun p => start g w (ofLex p).1) := by
  let m : Fin (n+1) ×ₗ Bool := toLex (0,false)
  have h0 : m ∈ seats Finset.univ D := Circle.mem_seats.mpr (Finset.mem_univ _)
  have h1 (p : Fin (n+1) ×ₗ Bool) : m ≤ p := by
    rw [Prod.Lex.le_iff]
    rcases (Fin.zero_le (ofLex p).1).eq_or_lt with he | ht
    · exact .inr ⟨he,Bool.false_le _⟩
    · exact .inl ht
  have h2 (p) (hp : p ∈ seats Finset.univ D) (hm : p ≠ m) :
      ∃ k : Fin n, (ofLex p).1 = k.succ := by
    have h3 : (ofLex p).1 ≠ 0 := fun e => hm ((Duration.single_seat hp (by rwa [e])).symm.trans
      (congrArg (fun z => toLex (z,false)) e))
    exact ⟨_,(Fin.succ_pred _ h3).symm⟩
  refine edge_error hσ h0 h1 hf hg hB
    (V := fun p => start g v (ofLex p).1) (fun p => start_good hg.le hv _)
    (fun p => start_good hg.le hw _) ?_ (fun u p => start u v (ofLex p).1) (fun _ => rfl) ?_ rfl
  · intro p hp hm
    obtain ⟨k,hk⟩ := h2 p hp hm
    simp only [hk,start,Fin.cons_succ]
    rcases hr k with h | ⟨h,hkD,hkw,hl⟩
    · exact .inl h
    refine .inr ⟨h,hkw,fun q hq hqm hqp => ?_⟩
    obtain ⟨l,he⟩ := h2 q hq hqm
    simp only [he,Fin.cons_succ]
    refine hl l fun e => hqp ?_
    rw [← Duration.single_seat hq (by rw [he,e]; exact hkD),
      ← Duration.single_seat hp (by rw [hk]; exact hkD),he,hk,e]
  · intro u p hp hm
    obtain ⟨k,hk⟩ := h2 p hp hm
    simp [hk,start]

theorem interpolate_word (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (x : Fin (n+1) → Site) (hD : 0 ∉ D)
    (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1) (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1)
    (hB : 0 ≤ B) (hv : ∀ k, ∑ a ∈ Finset.univ.erase i, v k a ^ 2 ≤ 1)
    (hw : ∀ k, ∑ a ∈ Finset.univ.erase i, w k a ^ 2 ≤ 1)
    (hr : ∀ k, (v k = g ∨ v k = -g) ∨ (1 ≤ B ∧ k.succ ∉ D ∧ w k = -g ∧ ∀ l, l ≠ k → v l = w l)) :
    |Circle.word i j ν R (start f v) x Finset.univ D -
      ((1 - ratio i f g) * Circle.word i j ν R (start g v) x Finset.univ D +
        ratio i f g * Circle.word i j ν R (start (-g) v) x Finset.univ D)| ≤
      B * Circle.word i j ν R (start g w) x Finset.univ D := by
  have hd := Growth.double_pos h hij R
  simp only [Circle.word,← mul_div_assoc,← add_div,← sub_div,abs_div,
    abs_of_pos (show 0 < (√(axial i j ν R) / √2) ^ (Finset.univ \ D).card * double i j ν R ^ D.card from
      by have := Growth.axial_pos h hij R; positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let t (F) := Circle.tendsto_pack h hij F x Finset.univ D
  refine le_of_tendsto_of_tendsto (((t (start f v)).sub
      (((t (start g v)).const_mul _).add ((t (start (-g) v)).const_mul _))).abs)
    ((t (start g w)).const_mul _) (.of_forall fun m => ?_)
  simp only [Circle.tour_pack,Circle.pack,Circle.wire,← mul_div_assoc,← add_div,← sub_div,abs_div,
    abs_of_nonneg ENNReal.toReal_nonneg,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun σ hσ => ?_)) ENNReal.toReal_nonneg
  have h0 := ((Circle.wick_bound (u := Prod.fst) (v := torusTarget (dyadicProjection m))
    hij (Circle.strength h m)
    (fun p : Fin (n+1) ×ₗ Bool => dyadicProjection m (x (ofLex p).1)) (seats Finset.univ D)
      (q := 1) (fun _ => one_pos) le_rfl).1 σ hσ).1
  rw [← mul_assoc (1 - _),← mul_assoc (ratio _ _ _),← add_mul,← sub_mul,abs_mul,abs_of_nonneg h0,
    ← mul_assoc B]
  exact mul_le_mul_of_nonneg_right (seat_error hσ hD hf hg hB hv hw hr) h0


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
