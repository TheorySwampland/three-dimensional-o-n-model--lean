module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Window
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The observed derivative and logarithmic gain on a normalized cluster
orbit are determined by the moments of the law at that very time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical NonGaussian Filter MeasureTheory
open FirstZero.Ball (RealWord)
open Speed (spacing)
open Equator.Orbit
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p)

include hν hS hp hμ

theorem hasDerivAt_orbit_word {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest) (d : ℝ) :
    HasDerivAt (fun u => RealWord (timeAct p u μ) l f)
      (variation (timeAct p d μ) l f -
        n * rate (timeAct p d μ) p * RealWord (timeAct p d μ) l f) d := by
  obtain ⟨s, hs, hY⟩ := realization hμ
  let D (P : FieldLaw 2) := variation P l f - n * rate P p * RealWord P l f
  have hc : Continuous (fun u => D (timeAct p u μ)) :=
    (continuous_variation hν hS hp hμ l f).sub
      ((continuous_const.mul (continuous_rate hν hS hp hμ)).mul (continuous_word hν hS hp hμ l f))
  have hD {X : ℕ → FieldLaw 2} {P} (h : HasFieldLimit atTop X P) :
      Tendsto (fun j => D (X j)) atTop (𝓝 (D P)) :=
    (sync_variation h l f).sub (((sync_rate h p).const_mul (n : ℝ)).mul
      (h.2 n (fun j => componentTest (l j) (f j))).2.2)
  refine hasDerivAt_of_tendstoUniformlyOnFilter
    (f := fun j u => RealWord (law ν S (probeUnit ν S p) (spacing (s j + u))) l f)
    (uniform_response hν hS hp hs hY (D := D) hc hD d) ?_ ?_
  · filter_upwards [positive_window hν hS hp hs d] with z hz
    simpa only [mul_one] using!
      (hasDerivAt_word hS hz l f).comp z.2 ((hasDerivAt_id' z.2).const_add (s z.1))
  · exact Eventually.of_forall fun _ =>
      ((timeAct_limit hν hS hp hs hY tendsto_const_nhds).1.2 n
        (fun j => componentTest (l j) (f j))).2.2

theorem hasDerivAt_orbit (i : Separate.Test) (d : ℝ) :
    HasDerivAt (fun u => Separate.read i (timeAct p u μ)) (response i p (timeAct p d μ)) d :=
  hasDerivAt_orbit_word hν hS hp hμ i.l i.f d

theorem hasDerivAt_log_gain (d : ℝ) :
    HasDerivAt (fun u => Real.log (gain p (spacing u) μ)) (rate (timeAct p d μ) p) d := by
  obtain ⟨s, hs, hY⟩ := realization hμ
  let B (u : ℝ) := probeNorm ν S p (spacing u)
  refine hasDerivAt_of_tendstoUniformlyOnFilter
    (f := fun j u => Real.log (B (s j + u)) - Real.log (B (s j)))
    (uniform_response hν hS hp hs hY (D := fun ρ => rate ρ p) (continuous_rate hν hS hp hμ)
      (fun h => sync_rate h p) d) ?_ ?_
  · filter_upwards [positive_window hν hS hp hs d] with z hz
    simpa only [mul_one] using!
      (((hasDerivAt_log_norm hS hz).comp z.2
        ((hasDerivAt_id' z.2).const_add (s z.1))).sub_const (Real.log (B (s z.1))))
  · refine Eventually.of_forall fun u => ?_
    have ht := (timeAct_limit hν hS hp hs hY (tendsto_const_nhds (x := u))).2
    have hpos := eventually_pos hν hS hp
    refine (ht.log (gain_pos hp (cluster_unit hν hS hp hμ).1 _).ne').congr' ?_
    filter_upwards [hs.eventually hpos, (tendsto_atTop_add_const_right _ u hs).eventually hpos]
      with j hj hj'
    exact Real.log_div hj'.ne' hj.ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
