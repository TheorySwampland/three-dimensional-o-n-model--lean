module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Odd

/-! Odd moments of the time spent after given radii. A mark is read from the
radii q₀ at the start of the path, so the time used before is removed from
the mark and only the second harmonic remains at q₀. The remaining squared
radius of each double label stays as a factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Filter
open Bridge Bridge.Occupation Sector Arm
open StatisticalMechanics.PhaseDiagram XY XY.Current
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
  {T S : Table I} {q s : I → ℝ}

/-- A mark read from the radii q₀. -/
def later (q₀ : I → ℝ) (x : I) (T : Table I) : Table I :=
  Occupation.mark x T - (1 - q₀ x) • T

/-- Marks read from the radii q₀. -/
def laterMarked (q₀ : I → ℝ) : List I → Table I
  | [] => base g
  | x :: w => later q₀ x (laterMarked q₀ w)

omit [Fintype I] in
theorem active_sub (a : I) (T S : Table I) (c : ℝ) (p n : I → ℕ) :
    active a (T - c • S) p n = active a T p n - c • active a S p n := by
  simp only [active,Pi.sub_apply,Pi.smul_apply,smul_add]
  abel

omit [Fintype I] in
theorem close_sub (a : I) (T S : Table I) (c : ℝ) (p n : I → ℕ) :
    close a (T - c • S) p n = close a T p n - c • close a S p n := by
  simp only [close,Pi.sub_apply,Pi.smul_apply,smul_sub,smul_add,smul_comm c]
  abel

theorem equation_sub {g : Graph I E} (hT : Equation g T) (hS : Equation g S) (c : ℝ) :
    Equation g (T - c • S) := by
  intro a p n q hq
  rw [active_sub,close_sub]
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,map_sub,map_smul]
  rw [hT a p n q hq,hS a p n q hq]
  simp only [active_sub,map_sub,map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
  have hs : ∑ j, g.jump a j * (c * (stay a q) (active j S p n)) =
      c * ∑ j, g.jump a j * (stay a q) (active j S p n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  ring

omit [Fintype I] in
theorem radial_sub (hT : Radial q T) (hS : Radial q S) (c : ℝ) : Radial q (T - c • S) := by
  intro x p n
  simp only [Pi.sub_apply,Pi.smul_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    smul_eq_mul,hT x p n,hS x p n]
  ring

theorem laterMarked_equation (q₀ : I → ℝ) (w : List I) : Equation g (laterMarked g q₀ w) := by
  induction w with
  | nil => exact base_equation g
  | cons x _ ih => exact equation_sub (ih.mark x) ih _

theorem laterMarked_radial (hq : 0 ≤ q) (q₀ : I → ℝ) (w : List I) :
    Radial q (laterMarked g q₀ w) := by
  induction w with
  | nil => exact base_radial g hq
  | cons x _ ih => exact radial_sub (ih.mark x) ih _

omit [Fintype I] in
theorem later_expand (h : Radial s T) (q₀ : I → ℝ) (x : I) (p n : I → ℕ) :
    later q₀ x T p n s = (q₀ x - s x) * T p n s +
      (T (p + double x) n s + T p (n + double x) s) / 2 := by
  simp only [later,Pi.sub_apply,Pi.smul_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    smul_eq_mul,h.expand x p n]
  ring

theorem laterMarked_cons (hs : 0 ≤ s) (q₀ : I → ℝ) (x : I) (w : List I) (p n : I → ℕ) :
    laterMarked g q₀ (x :: w) p n s = (q₀ x - s x) * laterMarked g q₀ w p n s +
      (laterMarked g q₀ w (p + double x) n s + laterMarked g q₀ w p (n + double x) s) / 2 :=
  later_expand (laterMarked_radial g hs q₀ w) q₀ x p n

theorem laterMarked_nonneg (hs : 0 ≤ s) {q₀ : I → ℝ} (hq : s ≤ q₀) (w : List I) (p n : I → ℕ) :
    0 ≤ laterMarked g q₀ w p n s := by
  induction w generalizing p n with
  | nil => exact tagged_nonneg g s p n
  | cons x w ih =>
    rw [laterMarked_cons g hs]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hq x)) (ih p n))
      (div_nonneg (add_nonneg (ih _ _) (ih _ _)) zero_le_two)

theorem laterMarked_lower (hs : 0 ≤ s) {q₀ : I → ℝ} (hq : s ≤ q₀) (w : List I) :
    (w.map (fun x => q₀ x - s x)).prod * vacuum g s ≤ laterMarked g q₀ w 0 0 s := by
  induction w with
  | nil =>
    change (1:ℝ) * vacuum g s ≤ tagged g s 0 0
    rw [one_mul,tagged_zero]
  | cons x w ih =>
    rw [List.map_cons,List.prod_cons,mul_assoc,laterMarked_cons g hs]
    exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hq x))).trans
      (le_add_of_nonneg_right (div_nonneg (add_nonneg (laterMarked_nonneg g hs hq _ _ _)
        (laterMarked_nonneg g hs hq _ _ _)) zero_le_two))

theorem laterMarked_bound (hq : 0 ≤ q) (w : List I) (p n : I → ℕ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ X Y : List I, w.Perm (X++Y) →
      (∑ i, p i) + 2 * X.length = (∑ i, n i) + 2 * Y.length →
        base g (p+counts X) (n+counts Y) q ≤ B) :
    laterMarked g q w p n q ≤ B := by
  induction w generalizing p n with
  | nil =>
    by_cases he : ∑ i, p i = ∑ i, n i
    · simpa only [laterMarked,counts,add_zero] using h [] [] (.refl _) (by simp [he])
    · change base g p n q ≤ B
      rw [unbalanced g he]
      exact hb
  | cons x w ih =>
    rw [laterMarked_cons g hq,sub_self,zero_mul,zero_add]
    refine (div_le_iff₀ zero_lt_two).mpr ?_
    rw [mul_two]
    refine add_le_add (ih _ _ ?_) (ih _ _ ?_)
    · intro X Y hp he
      rw [add_assoc]
      refine h (x::X) Y (hp.cons x) ?_
      simp only [Pi.add_apply,Finset.sum_add_distrib,sum_double,List.length_cons] at he ⊢
      omega
    · intro X Y hp he
      rw [add_assoc]
      refine h X (x::Y) ((hp.cons x).trans (List.perm_middle.symm)) ?_
      simp only [Pi.add_apply,Finset.sum_add_distrib,sum_double,List.length_cons] at he ⊢
      omega

omit [Fintype I] in
private theorem close_unit (T : Table I) (a b : I) :
    close a T (unit b) 0 = if a = b then T 0 0 else 0 := by
  have hz : (unit b : I → ℕ) - unit b = 0 := funext fun _ => Nat.sub_self _
  by_cases he : a = b
  · subst a
    rw [close,hz]
    simp [unit]
  · simp [close,unit,he]

theorem later_identity (hq : 0 ≤ q) (a b : I) (w : List I) :
    (∫⁻ h, ENNReal.ofReal (laterMarked g q w 0 0 (h 0)) ∂Walk.paths g a b (initial q)) =
      ENNReal.ofReal (active a (laterMarked g q w) (unit b) 0 q) := by
  let T := laterMarked g q w
  rw [Walk.paths_stop g a b (initial q) (f := T 0 0) (T 0 0).continuous]
  refine Walk.integral_eq g (Q := q) (F := fun i s => active i T (unit b) 0 s)
    (Walk.stop_continuous b (T 0 0).continuous) (fun i => (active i T (unit b) 0).continuous)
    ?_ ?_ ?_ a (initial q) hq le_rfl
  · intro i s hs hu
    rw [Walk.stop]
    split
    · exact laterMarked_nonneg g hs hu w _ _
    · exact le_rfl
  · intro i s hs hu
    exact add_nonneg (laterMarked_nonneg g hs hu w _ _) (laterMarked_nonneg g hs hu w _ _)
  · intro i s hs _
    rw [show active i T (unit b) 0 s = _ from laterMarked_equation g q w i (unit b) 0 s hs,
      close_unit]
    refine congrArg (· + _) ?_
    by_cases he : i = b
    · rw [ite_eq_left he]
      simp only [Walk.stop,ite_eq_left he]
      rfl
    · simp [he,Walk.stop]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
