module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Bilinear

/-! Only two nonzero anchor tests survive simultaneous conjugation.
Their values are the unsigned mass difference and the two-colour
signed insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

variable {V : Type} {c d : V} {P : Kernel V} {X Y : Test V} {Z : ℝ}

def defect (P : Kernel V) (X Y : Test V) (Z : ℝ) : Kernel V :=
  fun u v w z => P u v w z * Z - X u v * Y w z

def Reflects (X : Test V) : Prop := ∀ u v, X u (minus v) = X u v

def Together (P : Kernel V) : Prop :=
  ∀ u v w z, P u (minus v) w (minus z) = P u v w z

theorem Together.defect (h : Together P) (hx : Reflects X) (hy : Reflects Y) (Z : ℝ) :
    Together (defect P X Y Z) := by
  intro u v w z
  simp only [Pattern.defect,h u v w z,hx u v,hy w z]

theorem minus_mark (c : V) (u v : V → Bool) :
    mode c true u (minus v) = -mode c true u v := by
  cases ha : v c <;> simp [mode,minus,ha,sign]

variable [Fintype V] [DecidableEq V]

theorem Reflects.vanish (hx : Reflects X) (c : V) :
    score X (mode c true) = 0 := by
  have h : score X (mode c true) = -score X (mode c true) := by
    simp only [score,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ =>
      Fintype.sum_bijective minus minus_involutive.bijective _ _ fun v => ?_
    rw [minus_mark,hx u v,neg_mul,neg_neg]
  linarith


theorem Together.odd (hp : Together P) (c d : V) {p q : Bool} (h : p ≠ q) :
    test P (mode c p) (mode d q) = 0 := by
  have hh : test P (mode c p) (mode d q) = -test P (mode c p) (mode d q) := by
    simp only [test,← Finset.sum_neg_distrib]
    have hi := (minus_involutive (V := V)).bijective
    refine Finset.sum_congr rfl fun u _ =>
      Fintype.sum_bijective minus hi _ _ fun v =>
        Finset.sum_congr rfl fun w _ => Fintype.sum_bijective minus hi _ _ fun z => ?_
    rw [hp u v w z]
    have hr (a : V) (r s : V → Bool) : mode a false r s = 1 := rfl
    cases p <;> cases q
    · exact (h rfl).elim
    · rw [minus_mark,hr,hr,one_mul,one_mul,neg_mul,neg_neg]
    · rw [minus_mark,hr,hr,mul_one,mul_one,neg_mul,neg_neg]
    · exact (h rfl).elim
  linarith

theorem test_defect (P : Kernel V) (X Y F G : Test V) (Z : ℝ) :
    test (defect P X Y Z) F G =
      test P F G * Z - score X F * score Y G := by
  rw [mul_comm (score X F)]
  simp only [test,score,defect,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
  ring

theorem score_const (X : Test V) (c : V) : score X (mode c false) = weight X := by
  simp [score,mode,weight]


theorem anchor_le (hp : Together P) (hx : Reflects X) (hy : Reflects Y)
    (hZ : 0 ≤ Z) (c d : V) (p q : Bool) :
    |test (defect P X Y Z) (mode c p) (mode d q)| ≤
      |test P (mode c false) (mode d false) * Z - weight X * weight Y| +
        |test P (mode c true) (mode d true)| * Z := by
  by_cases h : p = q
  · subst q
    rw [test_defect]
    cases p
    · rw [score_const,score_const]
      exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hZ)
    · rw [hx.vanish,hy.vanish,zero_mul,sub_zero,abs_mul,abs_of_nonneg hZ]
      exact le_add_of_nonneg_left (abs_nonneg _)
  rw [(hp.defect hx hy Z).odd c d h,abs_zero]
  exact add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hZ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern
end
