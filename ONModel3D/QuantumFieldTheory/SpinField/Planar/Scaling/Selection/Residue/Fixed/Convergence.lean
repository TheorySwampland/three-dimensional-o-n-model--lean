module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Force

/-! Coefficient convergence with the ordinary topology on the complex
numbers. Formal differentiation gives continuity of every coefficient
of a substituted arc, regardless of convergence of the whole series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed

open Filter Finset Module PowerSeries Restriction
open scoped Topology

variable {ι : Type} [Fintype ι] {σ X : Type*} {l : Filter σ} {a : Terminal.Arc ι}

theorem arc_limit (ha : IsLocalHom a) {f : MvPowerSeries ι ℂ} {u : σ → MvPowerSeries ι ℂ}
    (h : ∀ i, Tendsto (fun s => MvPowerSeries.coeff i (u s)) l (𝓝 (MvPowerSeries.coeff i f)))
    (n : ℕ) :
    Tendsto (fun s => coeff n (a (u s))) l (𝓝 (coeff n (a f))) := by
  induction n using Nat.strong_induction_on generalizing u f with
  | ind n ih =>
    cases n with
    | zero =>
      simpa only [coeff_zero_eq_constantCoeff_apply, constant ha,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using h 0
    | succ n =>
      have he : Tendsto (fun s => coeff n (derivative (a (u s)))) l
          (𝓝 (coeff n (derivative (a f)))) := by
        have hu (s : σ) := Terminal.derivative_arc a ha (u s)
        simp only [hu, Terminal.derivative_arc _ ha f, map_sum]
        apply tendsto_finsetSum
        intro j _
        simp only [coeff_mul]
        apply tendsto_finsetSum
        intro k hk
        have h₁ : k.1 + k.2 = n := mem_antidiagonal.mp hk
        refine Tendsto.mul_const _ (ih k.1 (by omega) ?_)
        intro d
        simp only [MvPowerSeries.coeff_pderiv]
        exact (h _).mul_const _
      have hn : (n:ℂ)+1 ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simpa only [coeff_derivative, mul_div_cancel_right₀ _ hn] using he.div_const ((n:ℂ)+1)

variable [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
  {u : σ → FormalMultilinearSeries ℝ X X}

/-- Fixed-position limits of the scalar coefficients of actual drift.
No operator-norm convergence is required of nonsymmetric representatives. -/
def Converges (l : Filter σ) (b : Basis ι ℝ X) (F : ι → MvPowerSeries ι ℂ)
    (u : σ → FormalMultilinearSeries ℝ X X) : Prop :=
  ∀ i d, Tendsto (fun s => MvPowerSeries.coeff d (force b (u s) i)) l
    (𝓝 (MvPowerSeries.coeff d (F i)))

theorem Converges.along (h : Converges l b F u) (ha : IsLocalHom a)
    {c : ℝ → X} {v : FormalMultilinearSeries ℝ ℝ X}
    (hr : Represents a (chart b v)) (hc : HasFPowerSeriesAt c v 0) (hc₀ : c 0 = 0)
    (k : ℕ) {x : X} (hx : ∀ i, coeff k (a (F i)) = (b.repr x i : ℂ)) :
    Tendsto (fun s => pull u (fun _ => v) s k) l (𝓝 x) := by
  have ht : Tendsto (fun s => b.equivFunL (pull u (fun _ => v) s k)) l (𝓝 (b.equivFunL x)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have he := arc_limit ha (h i) k
    simp only [(force_encodes b _).along b ha hr hc hc₀, hx] at he
    simpa only [Function.comp_def, Complex.ofReal_re, Basis.equivFunL_apply, pull] using
      (Complex.continuous_re.tendsto _).comp he
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    (b.equivFunL.symm.continuous.tendsto _).comp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed
end
