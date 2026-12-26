module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Continuity

/-! Continuity of the share integrals as the total radii vary.
These integrals remain defined when some radius vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open MeasureTheory LeeYang PhaseDiagram Split
open scoped unitInterval

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] {a b c d : Fin N}
  {u v : E → V} {J s : E → ℝ}

omit [Fintype V] in
theorem continuous_share : Continuous (fun p : (V → ℝ) × (V → I) => x p.1 p.2) := by
  unfold x
  fun_prop

theorem plus_eq (u v : E → V) (J s : E → ℝ) (r w : V → ℝ) :
    plus u v J s r w = Angular.Z u v J s w * Angular.Z u v J 0 (r-w) := by
  rw [Angular.Z_zero, Angular.Z, plus, base, mul_right_comm]

theorem continuous_plus (u v : E → V) (J s : E → ℝ) :
    Continuous fun p : (V → ℝ) × (V → I) => plus u v J s p.1 (x p.1 p.2) := by
  simp only [plus_eq]
  exact ((Angular.continuous_Z _ _ _ _).comp continuous_share).mul
    ((Angular.continuous_Z _ _ _ _).comp (continuous_fst.sub continuous_share))

theorem continuous_average {A : Type} [TopologicalSpace A] [LocallyCompactSpace A] [FirstCountableTopology A]
    {f : A → (V → I) → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun y => ∫ q, f y q := by
  have h := continuous_parametric_integral_of_continuous (μ := volume) hf
    (s := Set.univ) isCompact_univ
  simpa only [Measure.restrict_univ] using h

theorem continuous_mass (u v : E → V) (J s : E → ℝ) :
    Continuous fun r => mass r (plus u v J s r) :=
  continuous_average (f := fun r q => plus u v J s r (x r q)) (continuous_plus u v J s)

theorem continuous_weight (a b c d : Fin N) (u v : E → V) (J s : E → ℝ) :
    Continuous (weight a b c d u v J s) :=
  (continuous_exterior _ _ _ _ _ _ _).rexp.mul
    ((continuous_mass u v J s).comp (continuous_total a b c d))

theorem integrable_weight (a b c d : Fin N) (u v : E → V) (J s : E → ℝ) :
    Integrable (weight a b c d u v J s) (prior V N) :=
  (continuous_weight _ _ _ _ _ _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem mass_pos (hJ : ∀ e, 0 ≤ J e) (u v : E → V) (s : E → ℝ) (r : V → ℝ) :
    0 < mass r (plus u v J s r) := by
  let f (q) := plus u v J s r (x r q)
  have hc : Continuous f := (plus_weight u v hJ s r).cont.comp (x_cont r)
  have hp (q) : 0 < f q := mul_pos
    (mul_pos (Moderate.Coupling.tableSum_pos _) (Moderate.Coupling.tableSum_pos _))
    (zero_lt_one.trans_le (Moderate.Exchange.one_le_tableRatio hJ s _))
  have h := integral_exp_pos (μ := (volume : Measure (V → I)))
    (f := fun q => Real.log (f q))
    ((hc.log (fun q => (hp q).ne')).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  simp only [Real.exp_log (hp _)] at h
  exact h

theorem weight_pos (a b c d : Fin N) (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (s : E → ℝ)
    (η : V → Spin N) : 0 < weight a b c d u v J s η :=
  mul_pos (Real.exp_pos _) (mass_pos hJ u v s _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
