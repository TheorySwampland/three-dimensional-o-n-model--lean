module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Rank.Surface

/-! Lift a formal column of perturbations. The normalized high-order
coefficient tends to the terminal directional derivative. Compatibility
with stationary jets makes all lower coefficients exactly zero. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear

open PowerSeries Selection.Terminal Selection.Rank Filter Topology
open UniqueCFT.Rigidity.Approx (Conv)

theorem diagonal_zero (x : Plane) (N : ℕ) : diagonal N 0 x = constantCoeff x := by
  have hd := map_dvd (diagonal N 0) (X_dvd_iff.mpr
    (show constantCoeff (x-C (constantCoeff x)) = 0 by rw [map_sub,constantCoeff_C,sub_self]))
  rwa [diagonal_X,map_zero,zero_mul,map_sub,diagonal_C,zero_dvd_iff,sub_eq_zero] at hd

theorem diagonal_change (x : Plane) {l N : ℕ} (h : l ≤ N) :
    coeff (N+1+l) (diagonal N 1 x - diagonal N 0 x) = coeff l (coeff 1 x) := by
  rw [map_sub,coeff_diagonal,coeff_diagonal,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · simp
  intro j _ hj
  by_cases hj0 : j = 0
  · subst j; simp
  have hh : ¬ (N+1)*j ≤ N+1+l := by
    have := Nat.mul_le_mul_left (N+1) (show 2 ≤ j by omega)
    omega
  simp [hh]

variable {ι α : Type} [Fintype ι] {T : Observation ι α} {F : ι → MvPowerSeries ι ℂ}
    {a : Arc ι} {k : ℕ}

noncomputable def slope (T : Observation ι α) (a : Arc ι) (z : α) (u : ι → Series) : Series :=
  ∑ i, T.lift a (T.shift z i) * u i

noncomputable def delta (T : Observation ι α) (a : Arc ι) (z : α) (b : ℕ → Arc ι) (l N : ℕ) : ℂ :=
  coeff (N+1+l) (T.lift (b N) z - T.lift a z)

theorem terminal_slope {A : Surface ι} (hA : ∀ x, constantCoeff (A x) = a x)
    {u : ι → Series} (hu : ∀ i, derivative (A (MvPowerSeries.X i)) = C (u i)) (z : α) :
    coeff 1 (T.series A terminalRatio z) = slope T a z u := by
  have hc (p : Plane) : constantCoeff (derivative p) = coeff 1 p := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_derivative]
    simp
  have h0 (w) : constantCoeff (T.series A terminalRatio w) = T.lift a w :=
    congrFun ((T.base A a hA).unique (T.controlled a)) w
  rw [← hc,terminal_derivative,map_sum,slope]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,hu,h0,constantCoeff_C]

theorem high_column (hr : Reads F T.response) (hj : JetReading F T)
    (ha : IsLocalHom a) (hf : ∀ i, a (F i) = 0) (u : ι → Series)
    (hs : ∀ z, Conv (T.lift a z) → ∀ l < k, coeff l (slope T a z u) = 0) :
    ∃ b : ℕ → Arc ι, (∀ N i, b N (MvPowerSeries.X i) - a (MvPowerSeries.X i) = X^(N+1)*u i) ∧
      (∀ z, Conv (T.lift a z) → ∀ l < k, ∀ N ≥ k, delta T a z b l N = 0) ∧
      ∀ z, Tendsto (delta T a z b k) atTop (𝓝 (coeff k (slope T a z u))) := by
  let p (i) := C (a (MvPowerSeries.X i)) + C (u i) * X
  have hp (i) : constantCoeff (p i) = a (MvPowerSeries.X i) := by
    simp only [p,map_add,constantCoeff_C,map_mul,constantCoeff_X,mul_zero,add_zero]
  obtain ⟨A,hA,h⟩ := surface a ha p hp
  have hd (i) : derivative (A (MvPowerSeries.X i)) = C (u i) := by
    rw [h]
    unfold p
    rw [map_add,derivative_C,zero_add,derivative_C_mul_X]
  let b (N) := (diagonal N 1).comp A
  have he (z : α) {l N : ℕ} (hl : l ≤ N) :
      delta T a z b l N = coeff l (coeff 1 (T.series A (ratio N) z)) := by
    have hy (c : ℂ) : diagonal N c (T.series A (ratio N) z) =
        T.lift ((diagonal N c).comp A) z :=
      congrFun ((T.diagonal_controlled A N c).unique (T.controlled _)) z
    have hz : (diagonal N 0).comp A = a := AlgHom.ext fun x => (diagonal_zero _ N).trans (hA x)
    rw [← diagonal_change _ hl,hy,hy,hz]
    rfl
  have h0 (i) : T.lift a (T.row i) = 0 := by
    apply PowerSeries.ext
    intro n
    have hr' := hr a ha n (fun _ _ _ => by simp only [hf,map_zero]) i
    exact hr'.symm.trans (congrArg (coeff n) (hf i))
  have hF := first_force hr ha hf hA (k := k)
    (fun i l hl => by rw [terminal_slope hA hd]; exact hs _ (by rw [h0]; exact Conv.zero) l hl)
  refine ⟨b,fun N i => ?_,fun z hz l hl N hN => ?_,fun z => ?_⟩
  · simp only [b,AlgHom.comp_apply,h,p,map_add,diagonal_C,map_mul,diagonal_X,map_one,one_mul,
      add_sub_cancel_left,mul_comm]
  · rw [he z (hl.le.trans hN),stable_linear hj ha hf hA hF z hl hN,terminal_slope hA hd]
    exact hs z hz l hl
  rw [← terminal_slope hA hd]
  refine (series_limit T A z 1 k).congr' ?_
  filter_upwards [eventually_ge_atTop k] with N hN
  exact (he z hN).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear
