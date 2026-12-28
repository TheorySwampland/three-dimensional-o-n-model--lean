module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Front

/-! A physical hit survives the extra field edge. The injection of
complete words gives a lower bound for the field event with its
vacuum included, without passing a limit through a series of paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source

open Arrival NonGaussian NonGaussian.Bridge NonGaussian.Bridge.Chain
open scoped ENNReal Classical

variable {V E : Type}

def physical (A : V → Prop) : Option V → Prop
  | none => False
  | some x => A x

theorem mark_le (A : V → Prop) (w : List V) : mark A w ≤ mark (physical A) (extend w) := by
  by_cases h : ∃ x ∈ w, A x
  · have he : ∃ y ∈ extend w, physical A y := by
      obtain ⟨x,hx,hx'⟩ := h
      exact ⟨some x,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,hx,rfl⟩)),hx'⟩
    rw [mark,mark,ite_eq_left h,ite_eq_left he]
  · rw [mark,ite_eq_right h]
    exact zero_le

theorem prior_le (A : V → Prop) (w : List V) :
    mark A w ≤ Weak.priorMark none (physical A) (extend w) := by
  by_cases h : ∃ x ∈ w, A x
  · have he : Height.First (physical A) (· ≠ none) (extend w) := by
      induction w with
      | nil => simp at h
      | cons y w ih =>
        obtain ⟨x,hx,ha⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl ha
        · exact .inr ⟨by simp,ih ⟨x,hx,ha⟩⟩
    rw [mark,Weak.priorMark,ite_eq_left h,ite_eq_left he]
  · rw [mark,ite_eq_right h]
    exact zero_le

variable [Fintype V] [Fintype E] [DecidableEq V] (G : Bridge.Graph V E)
  {q : V → ℝ} {t : ℝ}

theorem reach_extend (hq : 0 ≤ q) (ht : 0 ≤ t) (a b : V) (A : V → Prop) :
    t/2 * (vacuum G q * (visit G q a b A).toReal) ≤
      vacuum (added G b) (table q t) *
        (Weak.reach (added G b) (table q t) (some a) none (physical A)).toReal := by
  let H := added G b
  let r := table q t
  have he : ENNReal.ofReal (t/2) * (Z G q * visit G q a b A) ≤
      Z H r * Weak.reach H r (some a) none (physical A) := by
    unfold visit Weak.reach tested
    rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
    refine le_trans ?_ (tsum_comp_le_tsum_of_injective (extend_injective (V:=V)) _)
    refine tsum_le_tsum fun w => ?_
    rw [mul_left_comm (Z G q),mul_left_comm (ENNReal.ofReal _),mul_left_comm (Z H r)]
    exact mul_le_mul' (prior_le A w) (ordinary_extend G q ht a b w)
  have hf : Z H r * Weak.reach H r (some a) none (physical A) ≠ ⊤ :=
    ENNReal.mul_ne_top (Z_top H r) (Weak.reach_finite H (table_nonneg hq ht))
  have hh := ENNReal.toReal_mono hf he
  simpa only [ENNReal.toReal_mul,Z,ENNReal.toReal_ofReal (vacuum_pos _ _).le,
    ENNReal.toReal_ofReal (div_nonneg ht zero_le_two)] using hh

theorem visit_extend (hq : 0 ≤ q) (ht : 0 ≤ t) (a b : V) (A : V → Prop) :
    t/2 * (vacuum G q * (visit G q a b A).toReal) ≤
      vacuum (added G b) (table q t) *
        (visit (added G b) (table q t) (some a) none (physical A)).toReal := by
  refine (reach_extend G hq ht a b A).trans (mul_le_mul_of_nonneg_left ?_ (vacuum_pos ..).le)
  exact ENNReal.toReal_mono (visit_finite _ (table_nonneg hq ht)) (Weak.reach_le_visit _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source
