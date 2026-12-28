module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixed
import Mathlib.Analysis.Normed.Operator.Asymptotics

/-! Apply the selected laws to moving visits. It suffices to control
the scalar probabilities of the finitely many words needed for the two
adjacent detector readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open Filter Asymptotics Meet
open scoped Topology Classical

variable {A E H σ : Type*} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter σ} {z y : σ → E} {a w : σ → ℝ}

/-- Formal probabilities of finitely specified words in moving
coordinates. No summability of their series is required. -/
abbrev Expansion (σ A E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∀ s : Finset Site, (↥s → A) → σ → FormalMultilinearSeries ℝ E ℝ

def Detector.series (D : Detector A E) (u : Expansion σ A E) (j : σ) :
    FormalMultilinearSeries ℝ E E :=
  fun n => ∑ x, ((ContinuousLinearMap.id ℝ ℝ).smulRight (D.test x)).compContinuousMultilinearMap
    (u D.sites x j n)

theorem Detector.jet_series (D : Detector A E) (u : Expansion σ A E)
    (m : ℕ) (y : σ → E) (j : σ) :
    jet (D.series u) m y j = ∑ x, jet (u D.sites x) m y j • D.test x := by
  simp only [jet_eq_sum, term, series, sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  rfl

/-- Scalar accuracy on each word. The order may depend on that word. -/
def Accurate (l : Filter σ) (y : σ → E) (a : σ → ℝ) (t : σ → Table A)
    (u : Expansion σ A E) (s : Finset Site) : Prop :=
  ∀ (x : ↥s → A) (R : ℕ), ∀ᶠ m in atTop,
    (fun j => jet (u s x) m y j - t j s x) =O[l] fun j => a j ^ R

theorem Detector.readout (D : Detector A E) {t : σ → Table A} {u : Expansion σ A E}
    {v : σ → E} (h : Accurate l y a t u D.sites)
    (hv : ∀ᶠ j in l, D.eval (t j) = v j) :
    Readout l y a v (D.series u) := by
  intro R
  filter_upwards [eventually_all.mpr (fun x => h x R)] with m hm
  let F (x : ↥D.sites → A) (j : σ) := (jet (u D.sites x) m y j - t j D.sites x) • D.test x
  have hs : (fun j => ∑ x, F x j) =O[l] fun j => a j ^ R := by
    refine IsBigO.fun_sum (A := F) fun x _ => ?_
    exact (((ContinuousLinearMap.id ℝ ℝ).smulRight (D.test x)).isBigO_comp _ l).trans (hm x)
  refine hs.congr' ?_ EventuallyEq.rfl
  filter_upwards [hv] with j hj
  rw [D.jet_series, ← hj, Detector.eval, ← Finset.sum_sub_distrib]
  simp only [F, sub_smul]

namespace Family

variable [MeasurableSpace A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    [NormedAddCommGroup H] {b : ℕ} {K : Channel b A} {X : Detector A E} {h : E → H}
    {U : E → Reader A} {G : E → Source} {p : E → Table A} (R : Family K X h U G p)

theorem visit (hz : Tendsto z l (𝓝 0)) (he : ∀ᶠ j in l, h (z j) = 0) :
    ∀ᶠ j in l, Realization K (U (z j)) (G (z j)) (p (z j))
      (R.field (z j)) (R.letter (z j)) ∧
      X.read (R.letter (z j)) = X.read (R.letter 0) + z j := by
  filter_upwards [hz.norm.eventually_le_const (by simpa using R.positive), he] with j hj hj'
  exact ⟨R.realizes _ hj hj', R.detects _ hj hj'⟩

theorem small {q : σ → Letters A} (hz : Tendsto z l (𝓝 0))
    (he : ∀ᶠ j in l, h (z j) = 0)
    (hq : Tendsto (fun j => X.read (q j)) l (𝓝 (X.read (R.letter 0))))
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ j in l, 0 ≤ w j) :
    Small l (fun j => X.read (R.letter (z j)) - X.read (q j)) w := by
  refine Small.of_readings (z := X.read (R.letter 0)) ?_ hq hw hn
  exact (show Tendsto (fun j => X.read (R.letter 0) + z j) l (𝓝 (X.read (R.letter 0)))
    by simpa using hz.const_add (X.read (R.letter 0))).congr'
      ((R.visit hz he).mono fun _ hj => hj.2.symm)

theorem tendsto_letter (hz : Tendsto z l (𝓝 0)) (he : ∀ᶠ j in l, h (z j) = 0)
    (hp : ContinuousAt p 0) :
    Tendsto (fun j => R.letter (z j)) l (𝓝 (R.letter 0)) := by
  rw [closed_entries.tendsto_nhds_iff, R.base.letter.table]
  exact (hp.tendsto.comp hz).congr' ((R.visit hz he).mono fun _ hj => hj.1.letter.table.symm)

/-- The adjacent detector uses the same window of actual letters,
enlarged only to the finite union of the fine supports. -/
theorem mixed {u : Expansion σ A E} {f : σ → FormalMultilinearSeries ℝ E E}
    (hz : Tendsto z l (𝓝 0)) (he : ∀ᶠ j in l, h (z j) = 0)
    (h₀ : Accurate l y a (p ∘ z) u X.sites)
    (h₁ : Accurate l y a (p ∘ z) u (K.support X.sites))
    (hf : ∀ᶠ j in l, f j = (X.pull K).series u j - X.series u j) :
    Mixed l y a X.read K.push (R.letter ∘ z) f := by
  have hv := R.visit hz he
  refine ⟨hv.mono fun _ hj => hj.1.letter.fixed, X.series u, (X.pull K).series u,
    X.readout h₀ ?_, (X.pull K).readout h₁ ?_, hf⟩
  · filter_upwards [hv] with j hj
    exact congrArg X.eval hj.1.letter.table.symm
  · filter_upwards [hv] with j hj
    exact (congrArg (X.pull K).eval hj.1.letter.table.symm).trans
      (X.read_pull K (R.letter (z j)))

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
