module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Amplitude
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Transfer.Gram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two-sided redraw controls the error of the regularized conditional
amplitude. The regularizer loses mass separately on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset

open Finset Matrix Redraw

variable {X Y U V Z I J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype Z]
    [DecidableEq U] [DecidableEq V] [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    {p : Matrix ((X × U) × (Y × V)) Z ℝ}

private def retention {X U I : Type} [Fintype X] [DecidableEq I]
    (w : X × U → ℝ) (a : X × U → I) (r : ℝ) (c : I × U) :=
  labelMass w a c.2 c.1 / (labelMass w a c.2 c.1 + r)

private theorem side_loss {X U I : Type} [Fintype X] [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] {w : X × U → ℝ}
    (hw : ∀ xu, 0 ≤ w xu) (hn : ∑ xu, w xu = 1) (a : X × U → I)
    {r : ℝ} (hr : 0 < r) :
    (∑ xu, w xu * (1 - retention w a r (Label.tag a xu))) ≤ r * Fintype.card I := by
  calc
    _ = ∑ c, mass (Label.tag a) w c * (1 - retention w a r c) :=
      (sum_tagged_mass (Label.tag a) w (fun c => 1 - retention w a r c)).symm
    _ = ∑ u, ∑ i, mass (Label.tag a) w (i,u) * (1 - retention w a r (i,u)) :=
      Fintype.sum_prod_type_right _
    _ ≤ ∑ u, ∑ _ : I, ringMass w u * r :=
      sum_le_sum fun u _ => sum_le_sum fun i _ => labelMass_loss hw a hr u i
    _ = _ := by
      have h : ∑ u, ringMass w u = 1 := (Fintype.sum_prod_type_right w).symm.trans hn
      simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,h,mul_one,mul_comm]

omit [Fintype I] [Fintype J] in
private theorem regularized_le_restore (hp : ∀ w z, 0 ≤ p w z)
    (a : X × U → I) (b : Y × V → J) {r : ℝ} (hr : 0 < r) (w : (X × U) × (Y × V)) (z : Z) :
    regularized p a b r w z ≤ Label.restore a b p w z := by
  apply mul_le_mul_of_nonneg_right _ (Label.table_nonneg (Label.tag a) (Label.tag b) hp _ _)
  apply mul_le_mul (regularColumn_le_cond (Label.left_nonneg hp) a hr w.1.2 w.1.1 (a w.1))
    (regularColumn_le_cond (Label.right_nonneg hp) b hr w.2.2 w.2.1 (b w.2))
    (regularColumn_nonneg (Label.right_nonneg hp) b hr _ _ _)
    (Label.cond_nonneg a (Label.left_nonneg hp) _ _ _)

set_option maxHeartbeats 800000 in
private theorem sum_regularized_slice (a : X × U → I) (b : Y × V → J) (r : ℝ) (z : Z) :
    (∑ w, regularized p a b r w z) =
      ∑ w, p w z * (retention (Label.left p) a r (Label.tag a w.1) *
        retention (Label.right p) b r (Label.tag b w.2)) := by
  let L := regularColumn (Label.left p) a r
  let R := regularColumn (Label.right p) b r
  let q := Label.labels a b p
  let f (c : (I × U) × (J × V)) :=
    retention (Label.left p) a r c.1 * retention (Label.right p) b r c.2
  calc
    _ = ∑ u, ∑ v, ∑ x, ∑ y, L u x (a (x,u)) * R v y (b (y,v)) * q ((a (x,u),u),(b (y,v),v)) z :=
      sum_split_pair (fun w : (X × U) × (Y × V) => regularized p a b r w z)
    _ = ∑ u, ∑ v, ∑ i, ∑ j, q ((i,u),(j,v)) z * f ((i,u),(j,v)) := by
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      refine (sum_label_factors (fun x => a (x,u)) (fun y => b (y,v)) (L u) (R v)
        (fun i j => q ((i,u),(j,v)) z)
        (regularColumn_support _ a r u) (regularColumn_support _ b r v)).trans ?_
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [show (∑ x, L u x i) = retention (Label.left p) a r (i,u) from sum_regularColumn _ a r u i,
        show (∑ y, R v y j) = retention (Label.right p) b r (j,v) from sum_regularColumn _ b r v j]
      exact mul_comm _ _
    _ = ∑ c, q c z * f c := (sum_split_pair (fun c : (I × U) × (J × V) => q c z * f c)).symm
    _ = _ := sum_tagged_mass (Prod.map (Label.tag a) (Label.tag b)) (p.col z) f

private theorem regularized_loss (hp : ∀ w z, 0 ≤ p w z) (ht : ∑ z, ∑ w, p w z = 1)
    (a : X × U → I) (b : Y × V → J) {r : ℝ} (hr : 0 < r) :
    (∑ z, ∑ w, p w z) - (∑ z, ∑ w, regularized p a b r w z) ≤
      r * (Fintype.card I + Fintype.card J) := by
  let l (x : X × U) := retention (Label.left p) a r (Label.tag a x)
  let k (y : Y × V) := retention (Label.right p) b r (Label.tag b y)
  have hL₁ : (∑ x, Label.left p x) = 1 := by
    simpa only [mul_one,ht] using (sum_left_weight p (fun _ => 1)).symm
  have hR₁ : (∑ y, Label.right p y) = 1 := by
    simpa only [mul_one,ht] using (sum_right_weight p (fun _ => 1)).symm
  have hL := side_loss (Label.left_nonneg hp) hL₁ a hr
  have hR := side_loss (Label.right_nonneg hp) hR₁ b hr
  calc
    _ = ∑ z, ∑ w, p w z * (1 - l w.1 * k w.2) := by
      simp only [mul_sub,mul_one,sum_sub_distrib,sum_regularized_slice,l,k]
    _ ≤ (∑ z, ∑ w, p w z * (1 - l w.1)) + ∑ z, ∑ w, p w z * (1 - k w.2) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hp w z)
      have hl : l w.1 ≤ 1 := labelMass_ratio_le_one (Label.left_nonneg hp) a hr _ _
      have hk : k w.2 ≤ 1 := labelMass_ratio_le_one (Label.right_nonneg hp) b hr _ _
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hk)]
    _ ≤ _ := by
      rw [sum_left_weight p (fun x => 1 - l x),sum_right_weight p (fun y => 1 - k y),mul_add]
      exact add_le_add hL hR

theorem pairedAmplitude_error (hp : ∀ w z, 0 ≤ p w z) (ht : ∑ z, ∑ w, p w z = 1)
    (a : X × U → I) (b : Y × V → J) {r : ℝ} (hr : 0 < r) :
    (∑ z, ∑ u, ∑ v, ∑ x, ∑ y, (Real.sqrt (p ((x,u),(y,v)) z) -
      Real.sqrt (ringWeight p u v z) * pairedAmplitude p a b r u v z x y)^2) ≤
      Label.leftError a p + Label.rightError b p + r * (Fintype.card I + Fintype.card J) := by
  let q := regularized p a b r
  have hq (w : (X × U) × (Y × V)) (z : Z) : 0 ≤ q w z := by
    exact mul_nonneg (mul_nonneg (regularColumn_nonneg (Label.left_nonneg hp) a hr _ _ _)
      (regularColumn_nonneg (Label.right_nonneg hp) b hr _ _ _))
      (Label.table_nonneg (Label.tag a) (Label.tag b) hp _ _)
  simp_rw [← sqrt_regularized hp a b hr]
  calc
    _ = ∑ z, ∑ w, (Real.sqrt (p w z) - Real.sqrt (q w z))^2 :=
      sum_congr rfl fun z _ => (sum_split_pair _).symm
    _ ≤ ∑ z, ∑ w, |p w z - q w z| :=
      sum_le_sum fun z _ => sum_le_sum fun w _ => Channel.sqrt_sub_sq (hp _ _) (hq _ _)
    _ ≤ (∑ z, ∑ w, |p w z - Label.restore a b p w z|) +
        ((∑ z, ∑ w, p w z) - ∑ z, ∑ w, q w z) := by
      have hnorm := ht.trans (Label.normalized a b hp ht).symm
      rw [hnorm,← sum_sub_distrib,← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      rw [← sum_sub_distrib,← sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      rw [show p w z - q w z = p w z - Label.restore a b p w z +
        (Label.restore a b p w z - q w z) by ring]
      exact (abs_add_le _ _).trans_eq
        (congrArg (fun x => |p w z - Label.restore a b p w z| + x)
          (abs_of_nonneg (sub_nonneg.mpr (regularized_le_restore hp a b hr w z))))
    _ ≤ _ := add_le_add (Label.error_le a b hp) (regularized_loss hp ht a b hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset
end
