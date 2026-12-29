module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Prefix

/-! Uniqueness and triangular dependence of limits of true finite predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Action Action.Series

variable {ι : Type*} {e : Estimates hk}
    {J : ℕ → Finset Site} {w u : ℕ → Density ι e}
    {T U : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

/-- The response is read coefficientwise in the actual observation Hilbert space. -/
def Approaches (w : ℕ → Density ι e) (J : ℕ → Finset Site)
    (T : (ι →₀ ℕ) → Module.End ℝ (regular hk)) : Prop :=
  ∀ d f, Tendsto (fun n => (coeff d ((w n).posterior (J n)) f).val) atTop (𝓝 (T d f).val)

theorem Approaches.determined (ht : Approaches w J T) (hu : Approaches u J U)
    {d : ι →₀ ℕ} (h : ∀ᶠ n in atTop, ∀ c : ι →₀ ℕ, c.degree ≤ d.degree →
      (w n).entry c = (u n).entry c) : T d = U d := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  refine tendsto_nhds_unique ((ht d f).congr' ?_) (hu d f)
  filter_upwards [h] with n hn
  rw [Density.posterior_prefix hn (J n) d le_rfl]

theorem Approaches.start (ht : Approaches w (fun n => cubes.box n) T) :
    T 0 = reverse e := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  refine tendsto_nhds_unique (ht 0 f) ?_
  simp only [coeff_zero_eq_constantCoeff_apply,Density.initial_read]
  exact Reverse.convergence (source hk) hk f.val

variable [DecidableEq ι]

theorem Approaches.form (ht : Approaches w J T) (x : Action.Series ι (regular hk)) (d : ι →₀ ℕ) :
    Tendsto (fun n => (Series.term d (operate ((w n).posterior (J n)) x)).val)
      atTop (𝓝 (Series.term d (lift T x)).val) := by
  simp only [operate,lift_term,Submodule.coe_sum]
  exact tendsto_finsetSum _ fun c _ => ht c.1 _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
