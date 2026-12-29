module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Definition

/-! Only the processed part of the next survivor set is visible.
An unrevealed mark can therefore be integrated using its original law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window.Ramp.Budget.Plan.Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}
    (ω : t.Ω U) {z w : t.Stops U} {S : Finset ↥(t.B U)} {i : ℕ}

theorem prior_congr (h : ∀ j ≤ i, t.alive j z = t.alive j w) :
    t.prior ω z i = t.prior ω w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he := ih fun j hj => h j (by omega)
    simp only [prior,he,deposit,active,h i (by omega),h (i+1) le_rfl]
    rfl

theorem state_congr (h : ∀ j ≤ i, t.alive j z = t.alive j w)
    (he : t.active ω (i+1) z ∩ S = t.active ω (i+1) w ∩ S) :
    t.exactAt ω i S z = t.exactAt ω i S w ∧ t.issued ω i S z = t.issued ω i S w := by
  have ha : t.active ω i z = t.active ω i w := by rw [active,active,h i le_rfl]
  have hd : (t.active ω i w ∩ S) \ t.active ω (i+1) z =
      (t.active ω i w ∩ S) \ t.active ω (i+1) w := by
    ext a
    simp only [mem_sdiff,mem_inter]
    have hl := Finset.ext_iff.mp he a
    simp only [mem_inter] at hl
    tauto
  constructor
  · rw [exactAt,exactAt,ha,he]
  · rw [issued,issued,t.prior_congr ω h,deposit,deposit,ha,hd]

theorem alive_update (z : t.Stops U) (a : ↥(t.B U)) (hz : i ≤ (z a).val)
    {l : t.StopIndex} (hl : i ≤ l.val) (j : ℕ) (hj : j ≤ i) :
    t.alive j (Function.update z a l) = t.alive j z := by
  ext c
  rw [mem_alive,mem_alive]
  by_cases he : c = a
  · subst c
    rw [Function.update_self]
    exact iff_of_true (hj.trans hl) (hj.trans hz)
  rw [Function.update_of_ne he]

variable {a : ↥(t.B U)} {l : t.StopIndex}

theorem state_before (ha : a ∉ S) (hz : i ≤ (z a).val) (hl : i ≤ l.val) :
    t.exactAt ω i S (Function.update z a l) = t.exactAt ω i S z ∧
      t.issued ω i S (Function.update z a l) = t.issued ω i S z := by
  apply t.state_congr ω (t.alive_update z a hz hl)
  ext c
  by_cases he : c = a
  · simp [he,ha]
  simp only [mem_inter,t.mem_active,Function.update_of_ne he]

theorem state_after (S : Finset ↥(t.B U)) (hz : i < (z a).val) (hl : i < l.val) :
    t.exactAt ω i S (Function.update z a l) = t.exactAt ω i S z ∧
      t.issued ω i S (Function.update z a l) = t.issued ω i S z := by
  apply t.state_congr ω (t.alive_update z a hz.le hl.le)
  rw [active,active,t.alive_update z a (show i+1 ≤ (z a).val from hz) hl (i+1) le_rfl]

private theorem inter_insert_eq (ha : a ∉ t.active ω i z) (S : Finset ↥(t.B U)) :
    t.active ω i z ∩ insert a S = t.active ω i z ∩ S := by
  ext b
  by_cases he : b = a <;> simp [he,ha]

theorem state_early (S : Finset ↥(t.B U)) (hz : (z a).val < i) :
    t.exactAt ω i S z = t.exactAt ω i (insert a S) z ∧
      t.issued ω i S z = t.issued ω i (insert a S) z := by
  have ha : a ∉ t.active ω i z := fun h => hz.not_ge ((t.mem_active ω).mp h).2
  have hb : a ∉ t.active ω (i+1) z :=
    fun h => ha (t.active_mono ω (Nat.le_succ i) h)
  have hs : t.active ω i z \ insert a S = t.active ω i z \ S := by
    ext b
    by_cases he : b = a <;> simp [he,ha]
  simp only [exactAt,issued,deposit,t.inter_insert_eq ω ha S,t.inter_insert_eq ω hb S,hs,
    and_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
