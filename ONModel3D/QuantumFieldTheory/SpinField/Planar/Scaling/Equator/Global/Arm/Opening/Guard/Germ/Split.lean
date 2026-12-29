module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Vanish
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A thin reading and two readings on opposite sides

Two readings on opposite sides of the plane through the axis are moved along
this plane into one half space, where the product is orthogonal to the thin
reading. Each pairing is analytic in the movement of one side, so the
orthogonality holds for the original position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ

open Critical MeasureTheory Filter QFTInfra.Foundation
open Recovery.Strong.Magnetic (info info_le info_mono)
open QFTInfra.WightmanAxiom (JointDistribution)
open scoped Topology

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {A B P Q Z : Field 2 → ℝ} {R L T d : ℝ}

/-- Movement along the first axis. -/
def slide (t : ℝ) : Move := shift ![-t, 0, 0]

private theorem slide_zero (ω : Field 2) : (slide 0).act ω = ω := Move.act_refl (fun x => by
  rw [slide, shift_point]
  ext k
  fin_cases k <;> simp) ω

private theorem pairing_analytic (hs : Setting μ M W) (hd : 0 < d)
    (hP : Measurable[info {x | x 1 < d / 2}] P) (hp : MemLp P 2 μ.toMeasure)
    (hQ : Measurable[info {x | d < x 1}] Q) (hq : MemLp Q 2 μ.toMeasure) :
    AnalyticOnNhd ℝ (fun t : ℝ => ∫ ω, P ω * Q ((slide t).act ω) ∂μ.toMeasure) Set.univ := by
  let X (ω : Field 2) := P ((shift ![0, d / 2, 0]).act ((mirror 1).act ω))
  let Y (ω : Field 2) := Q ((shift ![0, d, 0]).act ω)
  have hX : Half μ 1 X := by
    refine ⟨?_, (hp.comp_measurePreserving (hs.preserving _)).comp_measurePreserving
      (hs.preserving (mirror 1))⟩
    refine Move.act_local (U := {x | x 1 < 0}) (Move.act_local hP fun x hx => ?_) fun x hx => ?_
    · rw [shift_point] at hx
      have h : x 1 + d / 2 < d / 2 := hx
      change x 1 < 0
      linarith only [h]
    · change (mirror 1).point x 1 < 0 at hx
      rw [mirror_point, ite_eq_left rfl] at hx
      change 0 < x 1
      linarith only [hx]
  have hY : Half μ 1 Y := by
    refine ⟨Move.act_local hQ fun x hx => ?_, hq.comp_measurePreserving (hs.preserving _)⟩
    rw [shift_point] at hx
    have h : d < x 1 + d := hx
    change 0 < x 1
    linarith only [h]
  refine AnalyticOnNhd.congr isOpen_univ (hs.analytic hX hY (half_pos hd)) fun t _ => ?_
  have hm : Measurable fun ω => P ω * Q ((slide t).act ω) :=
    (hP.mono (info_le _) le_rfl).mul
      ((hQ.mono (info_le _) le_rfl).comp (slide t).continuous_act.measurable)
  change cross μ 1 X Y ![t, d / 2, 0] = _
  rw [cross, ← hs.invariant (shift ![0, d / 2, 0]) hm]
  refine integral_congr_ae (.of_forall fun ω => congrArg₂ (fun u v => P u * Q v) ?_
    (Move.act_comm (fun x => ?_) ω))
  · refine congrArg (shift ![0, d / 2, 0]).act ?_
    refine (Move.act_act (k := shift 0) (fun x => ?_) ω).trans
      (Move.act_refl (fun x => by rw [shift_point, add_zero]) ω)
    ext k
    rw [mirror_point, mirror_point, shift_point, add_zero]
    by_cases hk : k = 1 <;> simp [hk]
  · simp only [slide, shift_point]
    ext k
    fin_cases k <;> simp
    ring

/-- A pairing that vanishes for all far movements vanishes. -/
theorem Setting.continue_up (hs : Setting μ M W) (hd : 0 < d)
    (hP : Measurable[info {x | x 1 < d / 2}] P) (hp : MemLp P 2 μ.toMeasure)
    (hQ : Measurable[info {x | d < x 1}] Q) (hq : MemLp Q 2 μ.toMeasure)
    (h : ∀ t ≤ T, ∫ ω, P ω * Q ((slide t).act ω) ∂μ.toMeasure = 0) :
    ∫ ω, P ω * Q ω ∂μ.toMeasure = 0 := by
  have ha := (pairing_analytic hs hd hP hp hQ hq).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ (T - 1)) (by
      filter_upwards [Iio_mem_nhds (sub_one_lt T)] with t ht
      exact h t (le_of_lt ht)) (Set.mem_univ 0)
  simpa only [slide_zero, Pi.zero_apply] using ha

private theorem slide_mirror (t : ℝ) (ω : Field 2) :
    (slide t).act ((mirror 1).act ω) = (mirror 1).act ((slide t).act ω) :=
  Move.act_comm (fun x => by
    rw [slide, shift_point, shift_point]
    ext k
    rw [Pi.add_apply, mirror_point, mirror_point]
    fin_cases k <;> simp) ω

theorem Setting.continue_down (hs : Setting μ M W) (hd : 0 < d)
    (hP : Measurable[info {x | -(d / 2) < x 1}] P) (hp : MemLp P 2 μ.toMeasure)
    (hQ : Measurable[info {x | x 1 < -d}] Q) (hq : MemLp Q 2 μ.toMeasure)
    (h : ∀ t ≤ T, ∫ ω, P ω * Q ((slide t).act ω) ∂μ.toMeasure = 0) :
    ∫ ω, P ω * Q ω ∂μ.toMeasure = 0 := by
  have hmp := hP.mono (info_le _) le_rfl
  have hmq := hQ.mono (info_le _) le_rfl
  rw [← hs.invariant (F := fun ω => P ω * Q ω) (mirror 1) (hmp.mul hmq)]
  refine hs.continue_up (T := T) (P := fun ω => P ((mirror 1).act ω))
    (Q := fun ω => Q ((mirror 1).act ω)) hd (Move.act_local hP fun x hx => ?_)
    (hp.comp_measurePreserving (hs.preserving _)) (Move.act_local hQ fun x hx => ?_)
    (hq.comp_measurePreserving (hs.preserving _)) fun t ht => ?_
  · change -(d / 2) < (mirror 1).point x 1 at hx
    rw [mirror_point, ite_eq_left rfl] at hx
    exact neg_lt_neg_iff.mp hx
  · change (mirror 1).point x 1 < -d at hx
    rw [mirror_point, ite_eq_left rfl] at hx
    exact neg_lt_neg_iff.mp hx
  · simp only [← slide_mirror]
    refine Eq.trans ?_ (h t ht)
    have hm : Measurable fun ω => P ω * Q ((slide t).act ω) :=
      hmp.mul (hmq.comp (slide t).continuous_act.measurable)
    exact hs.invariant (mirror 1) hm

/-- A thin reading is orthogonal to products of bounded readings on the two
sides of the plane, at a positive distance from it. -/
theorem Setting.thin_split (hs : Setting μ M W) (hZ : Thin μ R Z) (hd : 0 < d)
    (hA : Measurable[info {x | d < x 1 ∧ |x 0| < L}] A) (ha : ∀ ω, |A ω| ≤ 1)
    (hB : Measurable[info {x | x 1 < -d ∧ |x 0| < L}] B) (hb : ∀ ω, |B ω| ≤ 1) :
    ∫ ω, Z ω * A ω * B ω ∂μ.toMeasure = 0 := by
  have hmA := hA.mono (info_le _) le_rfl
  have hmB := hB.mono (info_le _) le_rfl
  have hbound {F : Field 2 → ℝ} (hF : Measurable F) (hf : ∀ ω, |F ω| ≤ 1) :
      MemLp F 2 μ.toMeasure := .of_bound hF.aestronglyMeasurable 1 (.of_forall hf)
  have hprod {F G : Field 2 → ℝ} (hf : ∀ ω, |F ω| ≤ 1) (hg : ∀ ω, |G ω| ≤ 1) (ω : Field 2) :
      |F ω * G ω| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hf ω) (hg ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hcA (t : ℝ) := hmA.comp (slide t).continuous_act.measurable
  have hcB (t : ℝ) := hmB.comp (slide t).continuous_act.measurable
  have hfar {t : ℝ} (ht : t ≤ -(|L| + 2)) {x : Point 2} (hx : |x 0 + -t| < L) : x 0 < -1 := by
    linarith only [(abs_lt.mp hx).2, le_abs_self L, ht]
  have hboth {t u : ℝ} (ht : t ≤ -(|L| + 2)) (hu : u ≤ -(|L| + 2)) :
      ∫ ω, (Z ω * B ((slide u).act ω)) * A ((slide t).act ω) ∂μ.toMeasure = 0 := by
    have h := hs.thin_half (s := 1) hZ one_pos
      (F := fun ω => A ((slide t).act ω) * B ((slide u).act ω))
      (Measurable.mul (Move.act_local hA fun x hx => by
        rw [slide, shift_point] at hx
        exact hfar ht hx.2) (Move.act_local hB fun x hx => by
        rw [slide, shift_point] at hx
        exact hfar hu hx.2))
      (hbound ((hcA t).mul (hcB u)) (hprod (fun _ => ha _) fun _ => hb _))
    refine Eq.trans ?_ h
    refine integral_congr_ae (.of_forall fun ω => ?_)
    dsimp only
    ring
  have hup {u : ℝ} (hu : u ≤ -(|L| + 2)) :
      ∫ ω, (Z ω * A ω) * B ((slide u).act ω) ∂μ.toMeasure = 0 := by
    have h := hs.continue_up (T := -(|L| + 2)) (P := fun ω => Z ω * B ((slide u).act ω)) hd
      (Measurable.mul ((hZ.seen _ (half_pos hd)).mono (info_mono fun x hx =>
        (abs_lt.mp hx.2.1).2) le_rfl) (Move.act_local hB fun x hx => by
        rw [slide, shift_point] at hx
        have h₁ : x 1 + 0 < -d := hx.1
        change x 1 < d / 2
        linarith only [h₁, hd]))
      (hbound (hZ.measurable.mul (hcB u)) (hprod hZ.bound fun _ => hb _))
      (hA.mono (info_mono fun x hx => hx.1) le_rfl) (hbound hmA ha) fun t ht => hboth ht hu
    refine Eq.trans ?_ h
    refine integral_congr_ae (.of_forall fun ω => ?_)
    dsimp only
    ring
  exact hs.continue_down (T := -(|L| + 2)) (P := fun ω => Z ω * A ω) hd
    (Measurable.mul ((hZ.seen _ (half_pos hd)).mono (info_mono fun x hx =>
      (abs_lt.mp hx.2.1).1) le_rfl) (hA.mono (info_mono fun x hx => by
        have h₁ : d < x 1 := hx.1
        change -(d / 2) < x 1
        linarith only [h₁, hd]) le_rfl))
    (hbound (hZ.measurable.mul hmA) (hprod hZ.bound ha))
    (hB.mono (info_mono fun x hx => hx.1) le_rfl) (hbound hmB hb) fun u hu => hup hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ
end
