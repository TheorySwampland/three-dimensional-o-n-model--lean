module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Selection.Choice

/-! Before rejecting masked draws, the physical position requests and
exit requests are independent. Multiply their bounds on the true product law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory
open Equator.Window.Ramp.Budget.Plan
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}

open Geometry

def plans (U : Finset Site) := (t.law U).toMeasure.prod (t.exits U)

instance plans_probability (U : Finset Site) : IsProbabilityMeasure (t.plans U) := by
  unfold plans
  infer_instance

def cost (i : ℕ) := 1/(t.k:ℝ)^3 * t.survival i

theorem cost_pos (i : ℕ) : 0 < t.cost i :=
  mul_pos (div_pos zero_lt_one (pow_pos (Nat.cast_pos.mpr t.size.side_pos) _)) (t.survival_pos i)

theorem cost_bound (i : ℕ) : t.cost i ≤ N^(t.δ-3-Scale.k t.α (Q ν t.r N) (D ν t.r N)
    (t.height i)) := by
  have h : 1/(t.k:ℝ)^3 ≤ N^(t.δ-3) := by
    rw [← neg_sub _ _,Real.rpow_neg t.size.base.le,← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos t.size.base _) t.size.side_cube.1
  rw [sub_eq_add_neg (t.δ-3),Real.rpow_add t.size.base]
  exact mul_le_mul_of_nonneg_right h (t.survival_pos i).le

theorem joint_plan (S : Finset ↥(t.B U)) (y : ↥(t.B U) → Site)
    (n : ↥(t.B U) → ℕ) (hn : ∀ b ∈ S, n b ≤ t.f) :
    (t.plans U).real {q | ∀ b ∈ S, location t.r q.1 b = y b ∧ b ∈ t.alive (n b) q.2} ≤
      ∏ b ∈ S, t.cost (n b) := by
  have he : {q : t.Ω U × t.Stops U |
      ∀ b ∈ S, location t.r q.1 b = y b ∧ b ∈ t.alive (n b) q.2} =
      {ω : t.Ω U | ∀ b ∈ S, location t.r ω b = y b} ×ˢ
        {z : t.Stops U | ∀ b ∈ S, n b ≤ (z b).val} := by
    ext
    simp only [Set.mem_prod,Set.mem_ofPred_eq,t.mem_alive,forall_and]
  unfold cost
  rw [he,plans,measureReal_prod_prod,t.joint_survival S n hn,prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (t.joint_location S y)
    (prod_nonneg fun _ _ => (t.survival_pos _).le)

theorem family_plan {κ : Type} [Fintype κ] {g : κ → ↥(t.B U)} (hg : Function.Injective g)
    (y : κ → Site) (n : κ → ℕ) (hn : ∀ i, n i ≤ t.f) :
    (t.plans U).real {q | ∀ i, location t.r q.1 (g i) = y i ∧ g i ∈ t.alive (n i) q.2} ≤
      ∏ i, t.cost (n i) := by
  classical
  have h := t.joint_plan (univ.image g) (Function.extend g y 0) (Function.extend g n 0)
    (fun b hb => by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      rw [hg.extend_apply]
      exact hn i)
  rw [prod_image hg.injOn] at h
  simpa only [hg.extend_apply,forall_mem_image,mem_univ,true_imp_iff] using h

theorem prescribed {κ : Type} [Fintype κ] {x : κ → Site} (hx : Function.Injective x)
    (n : κ → ℕ) (hn : ∀ i, n i ≤ t.f) (U : Finset Site) :
    (t.plans U).real {q | ∀ i, ∃ b : ↥(t.B U), (q.1.2 b).val = x i ∧ b ∈ t.alive (n i) q.2} ≤
      ∏ i, t.cost (n i) := by
  classical
  let E : Set (t.Ω U × t.Stops U) :=
    {q | ∀ i, ∃ b : ↥(t.B U), (q.1.2 b).val = x i ∧ b ∈ t.alive (n i) q.2}
  by_cases he : E.Nonempty
  · obtain ⟨q,hq⟩ := he
    choose g hg _ using (show ∀ i, ∃ b : ↥(t.B U),
      (q.1.2 b).val = x i ∧ b ∈ t.alive (n i) q.2 from hq)
    have hi : Function.Injective g := fun i j hi => hx (by rw [← hg i,hi,hg])
    refine le_trans (measureReal_mono ?_) (t.family_plan hi (fun i => corner t.r (x i)) n hn)
    intro w hw i
    obtain ⟨b,hb,ha⟩ := hw i
    have heq : b = g i := by
      apply Subtype.ext
      have hl := (cell_iff t.size.side_pos).mpr (w.1.2 b).property
      have hr := (cell_iff t.size.side_pos).mpr (q.1.2 (g i)).property
      rw [hb] at hl
      rw [hg] at hr
      exact hl.symm.trans hr
    subst b
    exact ⟨congrArg (corner t.r) hb,ha⟩
  change (t.plans U).real E ≤ _
  rw [show E = ∅ from Set.not_nonempty_iff_eq_empty.mp he,measureReal_empty]
  exact prod_nonneg fun _ _ => (t.cost_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
