module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Response

/-! In the terminal system an arbitrary transverse formal velocity is
allowed. Scalar readings that agree on every centered arc agree on
the entire surface by interpolation on high-power substitutions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Rank

open PowerSeries Selection.Terminal Filter Topology

variable {ι α : Type} [Fintype ι] (T : Observation ι α) (A : Surface ι)

theorem terminal_derivative (z : α) :
    derivative (T.series A terminalRatio z) =
      ∑ i, T.series A terminalRatio (T.shift z i) * derivative (A (MvPowerSeries.X i)) := by
  let w (r : Degree) : ℂ := r.1
  have he : grade w (T.series A terminalRatio z) =
      ∑ i, T.series A terminalRatio (T.shift z i) * grade w (A (MvPowerSeries.X i)) := by
    apply entry_ext
    intro r
    apply T.euler_at A terminalRatio w (by simp [w]) r
    intro d hd
    by_cases hr : r.1 = 0
    · have hz : d.1 = 0 := Nat.eq_zero_of_le_zero (hd.1.trans_eq hr)
      simp [w,hr,hz]
    rw [terminalRatio,ite_eq_right hr]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr)
  simp only [w,transverse_grade] at he
  apply X_mul_cancel
  rw [he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem series_limit (z : α) (j k : ℕ) :
    Tendsto (fun N => coeff k (coeff j (T.series A (ratio N) z))) atTop
      (𝓝 (coeff k (coeff j (T.series A terminalRatio z)))) := by
  simp only [Observation.series,coeff_mk]
  exact ((continuous_apply z).tendsto _).comp (T.system.tendsto _ _)

variable {T A} {a : Arc ι} {F : ι → MvPowerSeries ι ℂ}

theorem series_unique (hA : ∀ x, constantCoeff (A x) = a x)
    {Y : α → Plane} (h0 : ∀ z, constantCoeff (Y z) = T.lift a z)
    (hd : ∀ z, derivative (Y z) =
      ∑ i, Y (T.shift z i) * derivative (A (MvPowerSeries.X i))) (z : α) :
    T.series A terminalRatio z = Y z := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,h0]
      exact congrFun ((T.base A a hA).unique (T.controlled a)) z
    | succ n =>
      have : CharZero Series := charZero_of_injective_ringHom (PowerSeries.C (R := ℂ)).injective
      have hn : (n:Series)+1 ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      apply mul_right_cancel₀ hn
      rw [← coeff_derivative,← coeff_derivative,terminal_derivative,hd,map_sum,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_mul,coeff_mul]
      refine Finset.sum_congr rfl fun d h => ?_
      have := Finset.mem_antidiagonal.mp h
      rw [ih d.1 (by omega)]

theorem terminal_reading (ha : IsLocalHom a) (hA : ∀ x, constantCoeff (A x) = a x)
    {p : MvPowerSeries ι ℂ} {z : α}
    (hz : ∀ b : Arc ι, IsLocalHom b → T.lift b z = b p) :
    T.series A terminalRatio z = A p := by
  ext j k
  apply tendsto_nhds_unique (series_limit T A z j k)
  refine tendsto_const_nhds.congr fun N => ?_
  symm
  apply extract (N := N)
  intro c
  have h := congrFun ((T.diagonal_controlled A N c).unique
    (T.controlled ((diagonal N c).comp A))) z
  exact congrArg (coeff _) (h.trans (hz _ (local_diagonal a ha A hA N c)))

theorem stationary_surface (hr : Reads F T.response) (ha : IsLocalHom a)
    (hA : ∀ x, constantCoeff (A x) = a x)
    (hz : ∀ i, T.series A terminalRatio (T.row i) = 0) (i : ι) : A (F i) = 0 := by
  have ht := T.restricts (G := T.response)
    fun b _ => ⟨T.lift b,T.controlled b,fun _ => rfl⟩
  have hc : Comparison (fun i => A (F i)) (fun N => T.system.output A (ratio N)) := by
    intro N c
    have hl := local_diagonal a ha A hA N c
    simp only [ht A N c hl]
    exact hr _ hl
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  apply (hc.through (T.system.limit A) n).mpr _ i n le_rfl
  intro j k _
  change coeff k (T.series A terminalRatio (T.row j)) = 0
  rw [hz,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Rank
