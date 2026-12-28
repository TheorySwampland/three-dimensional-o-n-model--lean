module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Center

/-! Extract a whole component of a nonempty row. If an ordinary label
is specified, the component contains it. The remainder is the full
physical moment on the original graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component

open StatisticalMechanics.Susceptibility.Average Trail
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

theorem select (X Y p n : List V)
    (h : 0 < X.length + Y.length + p.length + n.length)
    (z : Option V) (hz : ∀ x, z = some x → x ∈ p ++ n) : Selected R X Y p n z := by
  cases z with
  | some x => exact specified R X Y p n x (hz x rfl)
  | none =>
    cases p with
    | cons x p => exact ordinary R x X Y p n (by simp)
    | nil =>
      cases n with
      | cons x n => exact selected_comm R (ordinary R x Y X n [] (by simp))
      | nil =>
        cases X with
        | cons x X => exact center R x X Y
        | nil =>
          cases Y with
          | cons y Y => exact selected_comm R (center R y Y [])
          | nil => simp at h

theorem split (X Y p n : List V)
    (h : 0 < X.length + Y.length + p.length + n.length)
    (z : Option V) (hz : ∀ x, z = some x → x ∈ p ++ n) :
    ∃ (A B u v X' Y' p' n' : List V) (c : ℝ),
      X.Perm (A ++ X') ∧ Y.Perm (B ++ Y') ∧ p.Perm (u ++ p') ∧ n.Perm (v ++ n') ∧
      0 < A.length + B.length + u.length + v.length ∧
      (p ++ n ≠ [] → u ++ v ≠ []) ∧ (∀ x, z = some x → x ∈ u ++ v) ∧
      0 ≤ c ∧ Group R A B u v c ∧
      value R X Y p n ≤ price (size X Y p n) * c * value R X' Y' p' n' := by
  obtain ⟨A,B,u,v,X',Y',p',n',c,hx,hy,hp,hn,he,ho,hz',hc,hg,ht⟩ := select R X Y p n h z hz
  refine ⟨A,B,u,v,X',Y',p',n',c,hx,hy,hp,hn,he,ho,hz',hc,hg,?_⟩
  rw [fee_initial,div_le_iff₀' (price_pos _),← mul_assoc] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component
end
