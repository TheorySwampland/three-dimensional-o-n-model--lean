module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Back

/-! Moving a reflection from the exterior back into the ball cannot
increase its radial norm. Any positive increase would persist on the
next iterate and give unbounded squares in the same ordinary ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical MeasureTheory QFTInfra.Foundation Stress
open Selection.Letter.Packet.Field.Radial
open scoped RealInnerProductSpace

private theorem compare {X H : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P T : X → H)
    (hp : ∀ x, ‖P x‖ ≤ ‖x‖) (hs : ∀ x y, ⟪P x,T y⟫ = ⟪P y,T x⟫)
    (ht : ∀ x, ∃ y, ‖y‖ ≤ ‖x‖ ∧ P y = T x) (x : X) : ‖T x‖ ≤ ‖P x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  by_contra! h
  let d := ‖T x‖^2 - ‖P x‖^2
  have hd : 0 < d := sub_pos.mpr h
  have grow (n : ℕ) :
      ∃ y, ‖y‖ ≤ ‖x‖ ∧ n*d ≤ ‖P y‖^2 ∧ ‖P y‖^2+d ≤ ‖T y‖^2 := by
    induction n with
    | zero =>
      refine ⟨x,le_rfl,by simpa only [Nat.cast_zero,zero_mul] using sq_nonneg ‖P x‖,?_⟩
      exact (add_sub_cancel _ _).le
    | succ n ih =>
      obtain ⟨y,hy,hn,hy'⟩ := ih
      obtain ⟨z,hz,he⟩ := ht y
      refine ⟨z,hz.trans hy,?_,?_⟩
      · rw [he,Nat.cast_succ,add_mul,one_mul]
        exact (add_le_add hn le_rfl).trans hy'
      have h₁ := sq_nonneg ‖P y - T z‖
      rw [norm_sub_sq_real,hs y z,he,real_inner_self_eq_norm_sq] at h₁
      rw [he]
      linarith only [h₁,hy']
  obtain ⟨n,hn⟩ := exists_nat_gt (‖x‖^2/d)
  obtain ⟨y,hy,ha,_⟩ := grow n
  exact ((div_lt_iff₀ hd).mp hn).not_ge
    (ha.trans (pow_le_pow_left₀ (norm_nonneg _) ((hp y).trans hy) 2))

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ) (x : Point 2) (r : Spacing)

theorem exterior_le (T : interior Q x r → exterior s x r)
    (hn : ∀ v, ‖T v‖ ≤ ‖v‖)
    (hs : ∀ v w : interior Q x r, ⟪(v : Ambient Q),(T w : Ambient Q)⟫ = ⟪(w : Ambient Q),(T v : Ambient Q)⟫)
    (v : interior Q x r) :
    ‖outward s x r (T v)‖ ≤ ‖inward s x r v‖ := by
  refine compare (inward s x r) (fun y => outward s x r (T y)) (inward_norm s x r) ?_ ?_ v
  · intro a b
    rw [← pairing,← pairing]
    exact hs a b
  intro a
  obtain ⟨y,hy,he⟩ := back s x r (T a)
  exact ⟨y,hy.trans (hn a),he⟩

theorem pairing_le (T : interior Q x r → exterior s x r)
    (hn : ∀ v, ‖T v‖ ≤ ‖v‖)
    (hs : ∀ v w : interior Q x r, ⟪(v : Ambient Q),(T w : Ambient Q)⟫ = ⟪(w : Ambient Q),(T v : Ambient Q)⟫)
    (v w : interior Q x r) :
    |⟪(v : Ambient Q),(T w : Ambient Q)⟫| ≤ ‖inward s x r v‖ * ‖inward s x r w‖ := by
  rw [pairing s x r v (T w)]
  exact (abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (exterior_le s x r T hn hs w) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
