module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Paired

/-! Conditional label redraw at a fixed ring and exterior column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner

open Finset Matrix Redraw

variable {X U Y Z I : Type} [Fintype X] [Fintype U] [Fintype Y] [Fintype Z]
    [DecidableEq U] [DecidableEq I]

abbrev Table (X U Y Z : Type) := Matrix (X × U) (Y × Z) ℝ

def massZ (p : Table X U Y Z) (z : Z) := ∑ y, ∑ w, p w (y,z)

def ringColumn (p : Table X U Y Z) (u : U) (s : Y × Z) := ∑ x, p (x,u) s

def labelColumn (p : Table X U Y Z) (a : X × U → I) (u : U) (s : Y × Z) (i : I) :=
  Redraw.mass (Label.tag a) (p.col s) (i,u)

def labelGiven (p : Table X U Y Z) (a : X × U → I) (u : U) (s : Y × Z) (i : I) :=
  labelColumn p a u s i / ringColumn p u s

def regularized (p : Table X U Y Z) (a : X × U → I) (r : ℝ) : Table X U Y Z :=
  .of fun w s => Reset.regularColumn (row p) a r w.2 w.1 (a w) * labelColumn p a w.2 s (a w)

def tvLeft (p : Table X U Y Z) (a : X × U → I) : ℝ :=
  ∑ s, ∑ w, |p w s - redrawLeft (Label.tag a) (row p) (fun v => p v.1 v.2) (w,s)|

variable {p : Table X U Y Z}

omit [Fintype Y] [Fintype Z] in
theorem labelColumn_nonneg (hp : ∀ w s, 0 ≤ p w s) (a : X × U → I) (u : U) (s : Y × Z) (i : I) :
    0 ≤ labelColumn p a u s i  := Redraw.mass_nonneg _ (fun w => hp w s) _

omit [Fintype Y] [Fintype Z] in
theorem ringColumn_mul_labelGiven (hp : ∀ w s, 0 ≤ p w s)
    (a : X × U → I) (u : U) (s : Y × Z) (i : I) :
    ringColumn p u s * labelGiven p a u s i = labelColumn p a u s i := by
  by_cases hs : ringColumn p u s = 0
  · have hle : labelColumn p a u s i ≤ ringColumn p u s := by
      rw [labelColumn,Label.mass_tag]
      exact sum_le_sum fun x _ => by
        split_ifs
        · exact le_rfl
        · exact hp _ _
    rw [hs,zero_mul,le_antisymm (hle.trans_eq hs) (labelColumn_nonneg hp a u s i)]
  exact mul_div_cancel₀ _ hs

theorem regularized_nonneg (hp : ∀ w s, 0 ≤ p w s) (a : X × U → I) {r : ℝ} (hr : 0 < r)
    (w : X × U) (s : Y × Z) : 0 ≤ regularized p a r w s := by
  exact mul_nonneg (Reset.regularColumn_nonneg (fun w => sum_nonneg fun s _ => hp w s) a hr _ _ _)
    (labelColumn_nonneg hp a w.2 s (a w))

theorem regularized_formula (hp : ∀ w s, 0 ≤ p w s) (a : X × U → I) (r : ℝ)
    (x : X) (u : U) (s : Y × Z) :
    regularized p a r (x,u) s = ringColumn p u s * conditional p u x *
      (labelGiven p a u s (a (x,u)) / (Reset.labelMass (row p) a u (a (x,u)) + r)) := by
  change Reset.regularColumn (row p) a r u x (a (x,u)) * labelColumn p a u s (a (x,u)) = _
  rw [← ringColumn_mul_labelGiven hp a u s (a (x,u))]
  simp only [Reset.regularColumn,Matrix.of_apply,ite_true]
  change conditional p u x / _ * _ = _
  ring

variable [Fintype I]

omit [DecidableEq U] in
private theorem sum_label_column (a : X × U → I) (M : U → Matrix X I ℝ)
    (hM : ∀ u x i, a (x,u) ≠ i → M u x i = 0) (q : I × U → ℝ) :
    (∑ w : X × U, M w.2 w.1 (a w) * q (Label.tag a w)) =
      ∑ c : I × U, (∑ x, M c.2 x c.1) * q c := by
  rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun u _ => ?_
  change (∑ x, M u x (a (x,u)) * q (a (x,u),u)) = ∑ i, (∑ x, M u x i) * q (i,u)
  rw [← sum_fiberwise univ (fun x => a (x,u)) (fun x => M u x (a (x,u)) * q (a (x,u),u))]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ x ∈ fiber (fun x => a (x,u)) i, M u x i * q (i,u) := by
      refine sum_congr rfl fun x hx => ?_
      rw [mem_fiber.mp hx]
    _ = (∑ x, M u x i) * q (i,u) := by
      rw [sum_mul]
      exact sum_subset (subset_univ _) fun x _ hx => by
        rw [hM u x i (fun h => hx (mem_fiber.mpr h)),zero_mul]

private def retained (p : Table X U Y Z) (a : X × U → I) (r : ℝ) (c : I × U) :=
  Reset.labelMass (row p) a c.2 c.1 / (Reset.labelMass (row p) a c.2 c.1 + r)

private theorem sum_regularized (p : Table X U Y Z) (a : X × U → I) (r : ℝ) (s : Y × Z) :
    (∑ w, regularized p a r w s) = ∑ w, p w s * retained p a r (Label.tag a w) := by
  calc
    _ = ∑ c : I × U, (∑ x, Reset.regularColumn (row p) a r c.2 x c.1) * labelColumn p a c.2 s c.1 :=
      sum_label_column a _ (Reset.regularColumn_support _ a r) _
    _ = ∑ c : I × U, labelColumn p a c.2 s c.1 * retained p a r c := by
      refine sum_congr rfl fun c _ => ?_
      rw [Reset.sum_regularColumn,mul_comm]
      rfl
    _ = _ := Reset.sum_tagged_mass (Label.tag a) (p.col s) (retained p a r)

theorem regularized_mass_le (hp : ∀ w s, 0 ≤ p w s) (a : X × U → I) {r : ℝ} (hr : 0 < r) (s : Y × Z) :
    (∑ w, regularized p a r w s) ≤ ∑ w, p w s := by
  rw [sum_regularized]
  exact sum_le_sum fun w _ => mul_le_of_le_one_right (hp _ _)
    (Reset.labelMass_ratio_le_one (fun w => sum_nonneg fun s _ => hp w s) a hr _ _)

theorem regularized_ring_le (hp : ∀ w s, 0 ≤ p w s) (a : X × U → I) {r : ℝ} (hr : 0 < r)
    (u : U) (s : Y × Z) : ringColumn (regularized p a r) u s ≤ ringColumn p u s := by
  let M := Reset.regularColumn (row p) a r u
  let f (i : I) := labelColumn p a u s i
  let k (i : I) := retained p a r (i,u)
  have hq : (∑ x, M x (a (x,u)) * f (a (x,u))) = ∑ i, f i * k i := by
    rw [← sum_fiberwise univ (fun x => a (x,u)) (fun x => M x (a (x,u)) * f (a (x,u)))]
    refine sum_congr rfl fun i _ => ?_
    calc
      _ = ∑ x ∈ fiber (fun x => a (x,u)) i, M x i * f i := by
        exact sum_congr rfl fun x hx => by rw [mem_fiber.mp hx]
      _ = (∑ x, M x i) * f i := by
        rw [sum_mul]
        exact sum_subset (subset_univ _) fun x _ hx => by
          rw [show M x i = 0 from Reset.regularColumn_support _ a r u x i (fun h => hx (mem_fiber.mpr h)),zero_mul]
      _ = _ := by rw [show (∑ x, M x i) = k i from Reset.sum_regularColumn _ a r u i,mul_comm]
  change (∑ x, M x (a (x,u)) * f (a (x,u))) ≤ _
  rw [hq]
  calc
    _ ≤ ∑ i, f i := sum_le_sum fun i _ => mul_le_of_le_one_right (labelColumn_nonneg hp a u s i)
      (Reset.labelMass_ratio_le_one (fun w => sum_nonneg fun s _ => hp w s) a hr u i)
    _ = ringColumn p u s := by
      simp only [f,labelColumn,Label.mass_tag,Matrix.col_apply,← sum_filter]
      exact sum_fiberwise univ (fun x => a (x,u)) (fun x => p (x,u) s)

private theorem sum_redrawLeft (hp : ∀ w s, 0 ≤ p w s) (a : X × U → I) (s : Y × Z) :
    (∑ w, redrawLeft (Label.tag a) (row p) (fun v => p v.1 v.2) (w,s)) = ∑ w, p w s := by
  have he (w : X × U) : redrawLeft (Label.tag a) (row p) (fun v => p v.1 v.2) (w,s) =
      Label.cond a (row p) w.2 w.1 (a w) * labelColumn p a w.2 s (a w) := by
    rw [Label.cond_tag]
    rfl
  simp_rw [he]
  rw [show (∑ w, Label.cond a (row p) w.2 w.1 (a w) * labelColumn p a w.2 s (a w)) = _ from
    sum_label_column a (Label.cond a (row p)) (Label.cond_support a (row p))
      (fun c => labelColumn p a c.2 s c.1)]
  calc
    _ = ∑ c : I × U, Redraw.mass (Label.tag a) (p.col s) c * 1 := by
      refine sum_congr rfl fun c _ => ?_
      rw [Label.cond_sum,mul_one]
      let d := Redraw.mass (Label.tag a) (row p) c
      by_cases h : d = 0
      · have hle : labelColumn p a c.2 s c.1 ≤ d := by
          unfold labelColumn d Redraw.mass
          exact sum_le_sum fun w _ => single_le_sum (fun s _ => hp w s) (mem_univ s)
        have hq := le_antisymm (hle.trans_eq h) (labelColumn_nonneg hp a c.2 s c.1)
        rw [hq,mul_zero]
        exact hq.symm
      · rw [show _ / _ = (1 : ℝ) from div_self h,one_mul]
        rfl
    _ = _ := by
      simpa only [mul_one,Matrix.col_apply] using Reset.sum_tagged_mass (Label.tag a) (p.col s) (fun _ => 1)

theorem regularized_l1 (hp : ∀ w s, 0 ≤ p w s) (ht : ∑ s, ∑ w, p w s = 1)
    (a : X × U → I) {r : ℝ} (hr : 0 < r) :
    (∑ s, ∑ w, |p w s - regularized p a r w s|) ≤ tvLeft p a + r * Fintype.card I := by
  let Q := regularized p a r
  let R (w : X × U) (s : Y × Z) := redrawLeft (Label.tag a) (row p) (fun v => p v.1 v.2) (w,s)
  let k := retained p a r
  have hpRow (w : X × U) : 0 ≤ row p w := sum_nonneg fun s _ => hp w s
  have hle (w : X × U) (s : Y × Z) : Q w s ≤ R w s := by
    change _ ≤ (row p w / _) * _
    have hcond := Reset.regularColumn_le_cond hpRow a hr w.2 w.1 (a w)
    rw [Label.cond_tag] at hcond
    exact mul_le_mul_of_nonneg_right hcond (labelColumn_nonneg hp a w.2 s (a w))
  have hloss : (∑ s, ∑ w, (R w s - Q w s)) ≤ r * Fintype.card I := by
    simp only [sum_sub_distrib,R,Q,sum_redrawLeft hp,sum_regularized]
    change (∑ s, ∑ w, p w s) - (∑ s, ∑ w, p w s * k (Label.tag a w)) ≤ _
    have he : (∑ s, ∑ w, p w s) - (∑ s, ∑ w, p w s * k (Label.tag a w)) =
        ∑ w, row p w * (1 - k (Label.tag a w)) := by
      simp only [row,mul_sub,mul_one,sum_sub_distrib,sum_mul]
      rw [sum_comm (f := fun s w => p w s),sum_comm (f := fun s w => p w s * k (Label.tag a w))]
    rw [he,← Reset.sum_tagged_mass (Label.tag a) (row p) (fun c => 1 - k c),Fintype.sum_prod_type_right]
    calc
      _ ≤ ∑ u, ∑ _ : I, Reset.ringMass (row p) u * r :=
        sum_le_sum fun u _ => sum_le_sum fun i _ => Reset.labelMass_loss hpRow a hr u i
      _ = _ := by
        have h : ∑ u, Reset.ringMass (row p) u = 1 := by
          change ∑ u, weight p u = 1
          rw [sum_weight,sum_comm (f := fun w s => p w s),ht]
        simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,h,mul_one,mul_comm]
  calc
    _ ≤ ∑ s, ∑ w, (|p w s - R w s| + (R w s - Q w s)) := by
      refine sum_le_sum fun s _ => sum_le_sum fun w _ => ?_
      exact (abs_sub_le _ _ _).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr (hle w s))])
    _ = tvLeft p a + ∑ s, ∑ w, (R w s - Q w s) := by simp only [sum_add_distrib,tvLeft,R]
    _ ≤ _ := add_le_add le_rfl hloss

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner
end
