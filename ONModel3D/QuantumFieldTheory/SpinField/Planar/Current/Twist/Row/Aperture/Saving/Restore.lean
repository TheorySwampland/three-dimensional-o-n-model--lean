module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Join
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Follow

/-! Restore moving positive labels without selecting their negative
partners in advance. The first exit decomposition yields an upper
bound in general and equality if all sinks are outside. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Bridge.Chain.Signed (seen follow measurable_seen)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {D : I → Prop} {q : I → ℝ} {n : I → ℕ}

theorem join_eq (D : I → Prop) (x b : I) (hb : ¬ D b)
    {F : Reading I} (hF : Measurable F) (q : I → ℝ) :
    (∑ z, act (Cut.prefix g D x z) (act (bare g z b) F) q) = act (bare g x b) F q := by
  have h := (Cut.decompose g D x b hb (fun w => integrate w F q)).symm
  rw [tsum_prod',tsum_comm,tsum_fintype] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [Cut.act_act _ _ hF]
    exact tsum_congr fun u => tsum_congr fun v => by ring
  exact tsum_congr fun w => mul_comm ..

theorem step_seen (hq : 0 ≤ q) (D : I → Prop) (x : I) (p n : I → ℕ) :
    Z g q * step g D x q (fun e r => read g r (p + Pi.single e.2 1) n) =
      ∑ b, (n b : ℝ≥0∞) * ∑ z, act (Cut.prefix g D x z)
        (act (bare g z b) (seen g p (n-Pi.single b 1))) q := by
  have he : Z g q * step g D x q (fun e r => read g r (p + Pi.single e.2 1) n) =
      ∑ z, act (Cut.prefix g D x z) (seen g (p + Pi.single z 1) n) q := by
    rw [step,tsum_prod',tsum_comm,tsum_fintype,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [act,← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    by_cases hw : First D x (u,z)
    · simp only [Cut.prefix,move,ite_eq_left hw]
      rw [mul_left_comm,ENNReal.mul_div_cancel (Z_pos g q).ne' (Z_top g q)]
      rfl
    simp only [Cut.prefix,ite_eq_right hw,mul_zero,zero_mul]
  rw [he]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun z _ => ?_
  let F b := act (bare g z b) (seen g p (n-Pi.single b 1))
  have hm (b) : Measurable (F b) := measurable_act _ (measurable_seen g _ _)
  have hh (b) (_ : b ∈ Finset.univ) : Measurable fun r => (n b : ℝ≥0∞) * F b r :=
    (hm b).const_mul _
  refine (Marks.congr (Cut.prefix g D x z) hq (F := seen g (p + Pi.single z 1) n)
    (H := fun r => ∑ b, (n b : ℝ≥0∞) * F b r)
    (fun _ hr _ => follow g hr z p n)).trans ?_
  rw [Marks.act_sum _ Finset.univ (f := fun b r => (n b : ℝ≥0∞) * F b r) hh]
  exact Finset.sum_congr rfl fun b _ => act_scale _ (hm b) _ _

theorem step_restore_le (hq : 0 ≤ q) (D : I → Prop) (x : I) (p n : I → ℕ) :
    step g D x q (fun e r => read g r (p + Pi.single e.2 1) n) ≤
      read g q (p + Pi.single x 1) n := by
  apply (ENNReal.mul_le_mul_iff_right (Z_pos g q).ne' (Z_top g q)).mp
  rw [step_seen g hq]
  refine le_trans ?_ (follow g hq x p n).ge
  exact Finset.sum_le_sum fun b _ =>
    mul_le_mul_right (Cut.join_le g D x b (measurable_seen g _ _) q) _

theorem step_restore_eq (hq : 0 ≤ q) (hn : ∀ i, D i → n i = 0) (x : I) (p : I → ℕ) :
    step g D x q (fun e r => read g r (p + Pi.single e.2 1) n) =
      read g q (p + Pi.single x 1) n := by
  apply (ENNReal.mul_right_inj (Z_pos g q).ne' (Z_top g q)).mp
  rw [step_seen g hq]
  refine Eq.trans ?_ (follow g hq x p n).symm
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : D b
  · simp only [hn b hb,Nat.cast_zero,zero_mul]
  rw [join_eq g D x b hb (measurable_seen g _ _) q]

theorem two_restore_le (hq : 0 ≤ q) (D : I → Prop) (a : I × I) (p n : I → ℕ) :
    two g D a q (fun z _ s => read g s (p+pair z) n) ≤ read g q (p+pair a) n := by
  simp only [two,pair,← add_assoc]
  rw [add_right_comm p (Pi.single a.1 1)]
  refine le_trans ?_ (step_restore_le g hq D a.1 (p+Pi.single a.2 1) n)
  refine step_mono g hq fun e _ r hr => ?_
  rw [add_right_comm p (Pi.single a.2 1)]
  exact step_restore_le g hr.1 D a.2 _ _

theorem two_restore_eq (hq : 0 ≤ q) (hn : ∀ i, D i → n i = 0) (a : I × I) (p : I → ℕ) :
    two g D a q (fun z _ s => read g s (p+pair z) n) = read g q (p+pair a) n := by
  refine le_antisymm (two_restore_le g hq D a p n) ?_
  simp only [two,pair,← add_assoc]
  rw [add_right_comm p (Pi.single a.1 1),
    ← step_restore_eq g hq hn a.1 (p+Pi.single a.2 1)]
  refine step_mono g hq fun e _ r hr => ?_
  rw [add_right_comm p (Pi.single a.2 1)]
  exact (step_restore_eq g hr.1 hn a.2 _).ge

theorem two_restore (hq : 0 ≤ q) (hn : ∀ i, D i → n i = 0) (a : I × I) (p : I → ℕ) :
    two g D a q (fun z _ s => read g s (p+pair z) n) ≤ read g q (p+pair a) n :=
  (two_restore_eq g hq hn a p).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving
