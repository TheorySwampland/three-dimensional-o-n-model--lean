module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Energy

/-! Fold a pair of charges of sizes one or two. Each optional extra
unit charge is averaged over its own mirror pair, with multiplicity
even at a fixed site. This treats both the distant end in
`embedding/association/relative.md` and the mixed magnetic window in
`switch/visit/macro.md`, (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position

open StatisticalMechanics.PhaseDiagram XY

variable {I : Type}

/-- An omitted extra charge contributes the unit character. -/
def leg : Option I → Charge I
  | none => 1
  | some u => evaluation u

def value (z : I → Circle) : Option I → Circle
  | none => 1
  | some u => z u

theorem leg_apply (z : I → Circle) (i : Option I) : leg i z = value z i := by
  cases i <;> rfl

def insertion (k m : ℕ) (u v : I) (i j : Option I) : Charge I :=
  evaluation u ^ k / evaluation v ^ m * (leg i / leg j)

theorem insertion_apply (k m : ℕ) (u v : I) (i j : Option I) (z : I → Circle) :
    insertion k m u v i j z = z u ^ k / z v ^ m * (value z i / value z j) := by
  change (evaluation u ^ k) z / (evaluation v ^ m) z * (leg i z / leg j z) = _
  rw [ContinuousMonoidHom.pow_apply,ContinuousMonoidHom.pow_apply,leg_apply,leg_apply]
  rfl

/-- Four labelled choices, with no quotient for a repeated site. -/
def panel (T : I → I) (k m : ℕ) (u v : I) (i j : Option I) (z : I → Circle) : ℝ :=
  re (insertion k m u v i j z) + re (insertion k m u v (i.map T) j z) +
    (re (insertion k m u v i (j.map T) z) + re (insertion k m u v (i.map T) (j.map T) z))

theorem continuous_panel (T : I → I) (k m : ℕ) (u v : I) (i j : Option I) :
    Continuous (panel T k m u v i j) := by
  have h (a b) := continuous_re.comp (map_continuous (insertion k m u v a b))
  exact ((h _ _).add (h _ _)).add ((h _ _).add (h _ _))

private theorem first_average (a c d t : Circle) :
    re (a * (c * d / t)) + re (a * (c * d⁻¹ / t)) = 2 * re (a * (c / t)) * re d := by
  have h (b : Circle) : a * (c * b / t) = a * (c / t) * b := by
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [h,h,← div_eq_mul_inv,real_mul,real_div]
  ring

private theorem second_average (a c d t : Circle) :
    re (a * (c / (t * d))) + re (a * (c / (t * d⁻¹))) = 2 * re (a * (c / t)) * re d := by
  have h (b : Circle) : a * (c / (t * b)) = a * (c / t) / b := by
    simp only [div_eq_mul_inv,mul_inv]
    ac_rfl
  rw [h,h,div_inv_eq_mul,real_div,real_mul _ d]
  ring

private theorem angle_average (A B C D : Circle) :
    re (A * B / (C * D)) - re (A * B / (C * D⁻¹)) +
      (re (A * B⁻¹ / (C * D⁻¹)) - re (A * B⁻¹ / (C * D))) =
    4 * re (A/C) * im B * im D := by
  simp only [mul_div_mul_comm,real_div,real_mul]
  simp only [re,im,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,Complex.mul_im,
    Complex.conj_im,Complex.conj_re]
  ring

namespace Fold

variable (F : Fold I)

theorem panel_mirror (k m : ℕ) (u v : I) (i j : Option I) (z : I → Circle) :
    panel F.mirror k m u v i j (z ∘ F.mirror) =
      panel F.mirror k m (F.mirror u) (F.mirror v) i j z := by
  have hv (w : Option I) : value (z ∘ F.mirror) w = value z (w.map F.mirror) := by
    cases w <;> rfl
  have hm (w : Option I) : (w.map F.mirror).map F.mirror = w := by
    cases w <;> simp [F.involutive _]
  simp only [panel,insertion_apply,hv,hm,Function.comp_apply]
  ac_rfl

theorem value_angles (z : Pair I) (w : Option I) :
    value (F.angles z) w = value (F.center z) w * value (F.phase z) w := by
  cases w with
  | none => simp [value]
  | some w => exact F.angles_apply z w

theorem value_angles_mirror (z : Pair I) (w : Option I) :
    value (F.angles z) (w.map F.mirror) =
      value (F.center z) w * (value (F.phase z) w)⁻¹ := by
  cases w <;> simp [value,angles_apply]

def extra (w : Option I) : List (Option I × Option I) :=
  match w with
  | none => []
  | some i => [(F.pin i,none)]

theorem re_extra (z : Pair I) (w : Option I) :
    re (value (F.phase z) w) = word (F.extra w) z.2 := by
  cases w with
  | none => simp [value,re,extra,word]
  | some i => simp [value,re_phase,extra,word,offset]

def auxiliary (z : Pair I) (i j : Option I) : Circle :=
  value (F.center z) i / value (F.center z) j

theorem panel_angles (k m : ℕ) (u v : I) (i j : Option I) (z : Pair I) :
    panel F.mirror k m u v i j (F.angles z) =
      4 * re ((F.angles z u ^ k * F.auxiliary z i j) / F.angles z v ^ m) *
        word (F.extra i) z.2 * word (F.extra j) z.2 := by
  simp only [panel,insertion_apply,value_angles_mirror]
  simp only [value_angles]
  rw [first_average,first_average,← add_mul,← mul_add,second_average,re_extra,re_extra,
    auxiliary,div_mul_eq_mul_div]
  ring

/-- The factor `sin(2 b)` supplies one extra cosine in the difference field. -/
def doubling (k : ℕ) (u : I) : List (Option I × Option I) :=
  if k = 2 then [(F.pin u,none)] else []

theorem im_power (k : ℕ) (hk : k = 1 ∨ k = 2) (z : Pair I) (u : I) :
    im (F.offset z u ^ k) = (k : ℝ) * im (F.offset z u) * word (F.doubling k u) z.2 := by
  rcases hk with rfl | rfl
  · simp [doubling,word]
  · simp only [sq,im,Circle.coe_mul,Complex.mul_im,doubling,ite_true,word,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one,re,offset]
    push_cast
    ring

def centerCharge (k m : ℕ) (u v : I) (i j : Option I) : Charge (Option I) :=
  (evaluation (some (F.rep u)) ^ k *
    (leg (i.map (fun t => some (F.rep t))) / leg (j.map (fun t => some (F.rep t))))) /
      evaluation (some (F.rep v)) ^ m

theorem centerCharge_apply (k m : ℕ) (u v : I) (i j : Option I) (z : Pair I) :
    F.centerCharge k m u v i j z.1 =
      F.center z u ^ k * F.auxiliary z i j / F.center z v ^ m := by
  have h (w : Option I) :
      leg (w.map (fun t => some (F.rep t))) z.1 = value (F.center z) w := by
    cases w <;> rfl
  unfold centerCharge
  change (evaluation _ ^ k) z.1 * (leg _ z.1 / leg _ z.1) / (evaluation _ ^ m) z.1 = _
  rw [ContinuousMonoidHom.pow_apply,ContinuousMonoidHom.pow_apply,h,h]
  rfl

def marks (k m : ℕ) (u v : I) (i j : Option I) : List (Option I × Option I) :=
  F.doubling k u ++ F.doubling m v ++ F.extra i ++ F.extra j

/-- The even part of the tilted observable carries a sine at each end.
The factor sixteen counts two mirror choices per extra charge and the
two real-part differences. -/
theorem panel_difference {k m : ℕ} (hk : k = 1 ∨ k = 2) (hm : m = 1 ∨ m = 2)
    {u v : I} (hu : F.level u ≤ 0) (hv : F.level v ≤ 0)
    (i j : Option I) (z : Pair I) :
    (panel F.mirror k m u v i j (F.angles z) -
      panel F.mirror k m u (F.mirror v) i j (F.angles z)) +
    (panel F.mirror k m u v i j (F.angles z ∘ F.mirror) -
      panel F.mirror k m u (F.mirror v) i j (F.angles z ∘ F.mirror)) =
    16 * (k:ℝ) * (m:ℝ) * probe (F.centerCharge k m u v i j)
      (F.pin u) (F.pin v) none (F.marks k m u v i j) z := by
  have h₁ (w : I) (n : ℕ) :
      F.angles z w ^ n * F.auxiliary z i j =
        (F.center z w ^ n * F.auxiliary z i j) * F.phase z w ^ n := by
    rw [angles_apply,mul_pow,mul_right_comm]
  simp only [panel_mirror,F.involutive _,panel_angles,h₁]
  simp only [angles_apply,center_mirror,
    phase_mirror,F.phase_near z hu,F.phase_near z hv,mul_pow,inv_pow]
  simp only [probe,ContinuousMap.coe_mk,centerCharge_apply,marks,word_append]
  have he := angle_average (F.center z u ^ k * F.auxiliary z i j)
    (F.offset z u ^ k) (F.center z v ^ m) (F.offset z v ^ m)
  rw [F.im_power k hk,F.im_power m hm] at he
  change _ = 16 * (k:ℝ) * (m:ℝ) *
    (re _ * ((im (F.offset z u) * im (F.offset z v)) * _))
  linear_combination 4 * word (F.extra i) z.2 * word (F.extra j) z.2 * he

end Fold

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position
end
