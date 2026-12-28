module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Observation

/-! Scalar observations along a controlled arc. All labels are
differentiated within the family, so formal uniqueness follows by
induction on the parameter degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open PowerSeries

variable {ι α : Type} [Fintype ι] {T : Observation ι α}

def Observation.Controlled (T : Observation ι α) (a : Arc ι) (Y : α → Series) : Prop :=
  (∀ z, constantCoeff (Y z) = T.seed z) ∧
  ∀ z, derivative (Y z) = ∑ i, Y (T.shift z i) * derivative (a (MvPowerSeries.X i))

theorem Observation.Controlled.unique {a : Arc ι} {Y Z : α → Series}
    (hY : T.Controlled a Y) (hZ : T.Controlled a Z) : Y = Z := by
  funext z
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,hY.1,hZ.1]
    | succ n =>
      have hn : (n:ℂ)+1 ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      apply mul_right_cancel₀ hn
      rw [← coeff_derivative,← coeff_derivative,hY.2,hZ.2,map_sum,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_mul,coeff_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have h : d.1+d.2=n := Finset.mem_antidiagonal.mp hd
      rw [ih d.1 (by omega)]

variable (T : Observation ι α)

theorem Observation.weighted (A : Surface ι) (N : ℕ) (z : α) :
    grade (orderAt N) (T.series A (ratio N) z) =
      ∑ i, T.series A (ratio N) (T.shift z i) * grade (orderAt N) (A (MvPowerSeries.X i)) := by
  apply entry_ext
  intro r
  apply T.euler_at A _ _ (by simp [orderAt]) r
  intro d hd
  by_cases hr : r = 0
  · have he : d = 0 := bot_unique (hd.trans_eq hr)
    simp [he,hr,orderAt]
  change orderAt N r * (orderAt N d / orderAt N r) = _
  rw [mul_div_cancel₀ _ (orderAt_ne_zero N hr)]

theorem Observation.diagonal_controlled (A : Surface ι) (N : ℕ) (c : ℂ) :
    T.Controlled ((diagonal N c).comp A)
      (fun z => diagonal N c (T.series A (ratio N) z)) := by
  constructor
  · intro z
    rw [constant_diagonal,initial]
  intro z
  have he := congrArg (diagonal N c) (T.weighted A N z)
  simp only [map_sum,map_mul,diagonal_grade] at he
  apply X_mul_cancel
  rw [he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Observation.restricts {G : Response ι}
    (h : ∀ a : Arc ι, IsLocalHom a →
      ∃ Y : α → Series, T.Controlled a Y ∧ ∀ i, Y (T.row i) = G a i) :
    T.system.restricts G := by
  intro A N c ha i
  obtain ⟨Y,hY,hg⟩ := h _ ha
  have he := (T.diagonal_controlled A N c).unique hY
  exact (congrFun he (T.row i)).trans (hg i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end
