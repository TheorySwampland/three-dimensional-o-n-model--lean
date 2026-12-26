module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Linear

/-! Lift charge neutrality, sign and first-leg removal through the
positive span. The two factors at a paired label use the same state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal

open NonGaussian

def Sign (z : ℂ) (excess : Prop) : Prop :=
  z = (z.re : ℂ) ∧ 0 ≤ z.re ∧ (excess → z = 0)

private theorem re_mul (a : ℝ) (x : ℂ) : ((a : ℂ) * x).re = a * x.re := by
  simp [Complex.mul_re]

private theorem sign_mix {x y : ℂ} {a b : ℝ} {h : Prop}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : Sign x h) (hy : Sign y h) :
    Sign (a * x + b * y) h := by
  refine ⟨?_, ?_, fun he => by rw [hx.2.2 he, hy.2.2 he, mul_zero, mul_zero, add_zero]⟩
  · rw [hx.1, hy.1]
    simp
  · simpa only [Complex.add_re, re_mul] using
      add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1)

variable {ν : State} {p n : List Test}

theorem sign (hν : IsFreeBoundaryState betaChi ν) (hp : All p) (hn : All n) :
    Sign (value ν p n) (p.length ≠ n.length) := by
  refine extend (fun l => Sign (value ν l n) (l.length ≠ n.length)) (fun P => ?_) ?_ hp
  · refine extend (fun l => Sign (value ν (P.map spin) l) ((P.map spin).length ≠ l.length))
      (fun N => ?_) ?_ hn
    · simp only [value_spin, List.length_map]
      exact ⟨siteMoment_real hν P N, siteMoment_nonneg hν P N, siteMoment_unbalanced hν⟩
    · intro s t u v a b ha hb hu hv
      simp only [List.length_append, List.length_cons, value_right] at *
      exact sign_mix ha hb hu hv
  · intro s t u v a b ha hb hu hv
    simp only [List.length_append, List.length_cons, value_left] at *
    exact sign_mix ha hb hu hv

def Bound (ν : State) (x : Test) (p n : List Test) : Prop :=
  (value ν (x :: p) n).re ≤
    mark (fun y m => (value ν [x] [y]).re * (value ν p m).re) n

private theorem combine {x y X Y : ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ X) (hy : y ≤ Y) : a * x + b * y ≤ a * X + b * Y :=
  add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private theorem bound_head {u v : Test} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : Bound ν u p n) (hv : Bound ν v p n) :
    Bound ν (a • u + b • v) p n := by
  unfold Bound at *
  have he (l m : List Test) : (value ν ((a • u + b • v) :: l) m).re =
      a * (value ν (u :: l) m).re + b * (value ν (v :: l) m).re := by
    have h := value_left ν [] l m u v a b
    simp only [List.nil_append] at h
    rw [h, Complex.add_re, re_mul, re_mul]
  rw [he]
  refine (combine ha hb hu hv).trans_eq (mark_combine n ?_).symm
  intro y m
  rw [he, add_mul, mul_assoc, mul_assoc]

private theorem bound_left {x u v : Test} {a b : ℝ} {s t : List Test}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : Bound ν x (s ++ u :: t) n)
    (hv : Bound ν x (s ++ v :: t) n) :
    Bound ν x (s ++ (a • u + b • v) :: t) n := by
  unfold Bound at *
  rw [← List.cons_append, value_left, Complex.add_re, re_mul,
    re_mul, List.cons_append, List.cons_append]
  refine (combine ha hb hu hv).trans_eq (mark_combine n ?_).symm
  intro y m
  rw [value_left, Complex.add_re, re_mul, re_mul,
    mul_add, mul_left_comm _ a, mul_left_comm _ b]

private theorem bound_right {x u v : Test} {a b : ℝ} {s t : List Test}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : Bound ν x p (s ++ u :: t))
    (hv : Bound ν x p (s ++ v :: t)) :
    Bound ν x p (s ++ (a • u + b • v) :: t) := by
  unfold Bound at *
  rw [value_right, Complex.add_re, re_mul, re_mul]
  refine (combine ha hb hu hv).trans_eq (mark_insert ?_ ?_ s t).symm
  · intro m
    have he := value_right ν [x] [] [] u v a b
    simp only [List.nil_append] at he
    rw [he, Complex.add_re, re_mul, re_mul,
      add_mul, mul_assoc, mul_assoc]
  · intro y l r
    rw [value_right, Complex.add_re, re_mul, re_mul,
      mul_add, mul_left_comm _ a, mul_left_comm _ b]

private theorem bound_sites (hν : IsFreeBoundaryState betaChi ν) (x : Site)
    (p n : List Site) : Bound ν (spin x) (p.map spin) (n.map spin) := by
  unfold Bound
  rw [← List.map_cons, value_spin, mark_map, mark_erase]
  · refine (siteMoment_remove hν x p n).trans_eq ?_
    refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
    rw [value_spin]
    change _ = (value ν ([x].map spin) ([y].map spin)).re * _
    rw [value_spin, siteMoment_singleton hν, Complex.ofReal_re]
  · intro y l m h
    rw [value_spin, value_spin]
    have he : siteMoment ν p l = siteMoment ν p m := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
      dsimp only
      rw [(h.map (fun i => (StatisticalMechanics.PhaseDiagram.XY.point (σ i) : ℂ))).prod_eq]
    rw [he]

theorem bound (hν : IsFreeBoundaryState betaChi ν) {x : Test}
    (hx : Positive x) (hp : All p) (hn : All n) : Bound ν x p n := by
  induction hx with
  | mix _ _ ha hb hu hv => exact bound_head ha hb hu hv
  | atom a =>
    refine extend (fun l => Bound ν (spin a) l n) (fun P => ?_)
      (fun _ _ _ _ _ _ => bound_left) hp
    exact extend (fun l => Bound ν (spin a) (P.map spin) l) (bound_sites hν a P)
      (fun _ _ _ _ _ _ => bound_right) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal
end
