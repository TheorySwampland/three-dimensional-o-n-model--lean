module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Scale
import Mathlib.Tactic

/-! First variations of the pressure and edge means when the logarithmic
factors vary jointly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Moderate.Exchange (tableGain)
open Arrow (mean slope cov load total scale)

variable {V E Q U : Type} [TopologicalSpace Q] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {p : Q × U} {J : Q → E → ℝ} {r : Q → U → E → ℝ}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem continuous_scaled (hJ : Continuous J) :
    Continuous (fun z : Q × (E → ℝ) => scaled (J z.1) z.2) :=
  continuous_pi fun i => ((continuous_apply i).comp (hJ.comp continuous_fst)).mul
    (((continuous_apply i).comp continuous_snd).rexp)

omit [DecidableEq E] in
theorem continuous_slope (u v : E → V) (hJ : Continuous J) (hn : ∀ q, 0 ≤ J q)
    (t : E → ℝ) (i : E) :
    Continuous (fun z : Q × (E → ℝ) => Arrow.slope u v (scaled (J z.1) z.2) t i) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hh := (continuous_scaled hJ).continuousAt (x := z)
  have hp := scaled_nonneg (hn z.1) z.2
  exact (Leaf.continuousAt_mean u v i hh continuousAt_const hp).sub
    (Leaf.continuousAt_mean u v i hh continuousAt_const hp)

theorem RegularAt.pressure_scaled (u v : E → V) (hJ : Continuous J) (hn : ∀ q, 0 ≤ J q)
    (t : E → ℝ) (hr : ∀ i, RegularAt (fun q x => r q x i) p) :
    RegularAt (fun q x => tableGain u v (scaled (J q) (r q x)) t 1) p := by
  refine RegularAt.of_partial (u := r) (F := fun q z => tableGain u v (scaled (J q) z) t 1)
    (D := fun q i z => Arrow.slope u v (scaled (J q) z) t i)
    (fun q => partial_pressure u v (hn q) t) ?_ (continuous_slope u v hJ hn t) hr
  exact continuous_iff_continuousAt.mpr fun z => Leaf.continuousAt_tableGain u v
    (continuous_scaled hJ).continuousAt continuousAt_const (scaled_nonneg (hn z.1) z.2)

theorem RegularAt.mean_scaled (u v : E → V) (hJ : Continuous J) (hn : ∀ q, 0 ≤ J q)
    (t : E → ℝ) (e : E) (hr : ∀ i, RegularAt (fun q x => r q x i) p) :
    RegularAt (fun q x => mean u v (scaled (J q) (r q x)) t e) p := by
  refine RegularAt.of_partial (u := r) (F := fun q z => mean u v (scaled (J q) z) t e)
    (D := fun q i z => cov u v (scaled (J q) z) t (fun m => total m e) (load (Pi.single i 1)))
    (fun q => partial_count u v (hn q) t e) ?_ ?_ hr
  · exact continuous_iff_continuousAt.mpr fun z => Leaf.continuousAt_mean u v e
      (continuous_scaled hJ).continuousAt continuousAt_const (scaled_nonneg (hn z.1) z.2)
  exact fun i => continuous_iff_continuousAt.mpr fun z => Leaf.continuousAt_cov u v
    (Pi.single i 1) e (continuous_scaled hJ).continuousAt continuousAt_const
    (scaled_nonneg (hn z.1) z.2)

theorem derivative_scaled (u v : E → V) {A : E → ℝ} (hn : 0 ≤ A) (t : E → ℝ)
    {f : ℝ → E → ℝ} {d : E → ℝ} {s : ℝ} (hf : HasDerivAt f d s) :
    HasDerivAt (fun y => tableGain u v (scaled A (f y)) t 1)
      (∑ i, Arrow.slope u v (scaled A (f s)) t i * d i) s := by
  have hc (i) : Continuous (fun r => Arrow.slope u v (scaled A r) t i) := by
    have hj : Continuous (scaled A) := continuous_pi fun j =>
      continuous_const.mul (continuous_apply j).rexp
    refine continuous_iff_continuousAt.mpr fun r => ?_
    have hp := scaled_nonneg hn r
    exact (Leaf.continuousAt_mean u v i hj.continuousAt continuousAt_const hp).sub
      (Leaf.continuousAt_mean u v i hj.continuousAt continuousAt_const hp)
  have he := Stiffness.Mark.hasFDerivAt_of_partial
    (f := fun z => tableGain u v (scaled A z) t 1)
    (D := fun i z => Arrow.slope u v (scaled A z) t i) (partial_pressure u v hn t) hc (f s)
  exact (he.comp_hasDerivAt s hf).congr_deriv (by simp)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
