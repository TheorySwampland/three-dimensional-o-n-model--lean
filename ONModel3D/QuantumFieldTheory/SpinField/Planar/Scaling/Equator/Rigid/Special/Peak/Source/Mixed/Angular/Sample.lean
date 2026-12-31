module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Definition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continue the measured identity from a narrow interval of spatial
shifts and read the reciprocal relation by a cubic permutation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Peak.Wall (terminal tendsto_terminal)
open Peak.Wall.Width (Reading output)
open Thermal.Exclusion.Delete.Exterior (radius_limit time_order)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Selection.Threshold (Fiber)
open Insertion (axisSite)
open Displacement (step)
open WallFilter.Shift (Sliding tangent)
open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Geometry.Pulse (plane)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {t : ℕ → ℝ} {X : ℕ → Observable} {k : Fin 3} {a b : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : Fiber} {C : Frame P (u : Filter ℕ)} {j : P.E →ₗᵢ[ℝ] H}
    {M : Translation H} {x : H}

def Sample (A : Table u ν t X) (k : Fin 3) (f : ℂ → ℂ) : Prop :=
  ∀ a > (0:ℝ), ∀ z : ℝ, f z = ((a^6*A.H 2 ![none,none] (pair k a (a*z)) : ℝ) : ℂ)

variable {A : Table u ν t X} {f : ℂ → ℂ}

theorem pair_analytic (a z : ℝ) (k : Fin 3) :
    AnalyticAt ℝ (fun x : ℝ => pair k a (a*x)) z := by
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact analyticAt_const
  apply AnalyticAt.pi
  intro j
  change AnalyticAt ℝ (fun x : ℝ => (Pi.single 2 a : Point 2) j + (Pi.single k (a*x) : Point 2) j) z
  by_cases hj : j = k
  · subst j
    simp only [Pi.single_eq_same]
    exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  simp only [Pi.single_eq_of_ne hj]
  exact analyticAt_const

theorem sample (hk : k ≠ 2) (hf : AnalyticOnNhd ℂ f Angle.strip)
    (h : ∀ a > (0:ℝ), ∀ z ∈ Ioo (0:ℝ) (1/1024),
      f z = ((a^6*A.H 2 ![none,none] (pair k a (a*z)) : ℝ) : ℂ)) :
    Sample A k f := by
  intro a ha z
  have hu : AnalyticOnNhd ℝ (fun r : ℝ => f r) univ :=
    fun r _ => (hf r (by simp [Angle.strip])).restrictScalars.comp (Complex.ofRealCLM.analyticAt r)
  have hv : AnalyticOnNhd ℝ
      (fun r : ℝ => ((a^6*A.H 2 ![none,none] (pair k a (a*r)) : ℝ) : ℂ)) univ := by
    intro r _
    exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul
      (((A.read ![none,none]).analytic (pair_injective hk ha (a*r))).comp (f := fun x => pair k a (a*x)) (pair_analytic a r k)))
  refine hu.eqOn_of_preconnected_of_eventuallyEq hv isPreconnected_univ
    (mem_univ (1/2048:ℝ)) ?_ (mem_univ z)
  filter_upwards [Ioo_mem_nhds (by norm_num : (0:ℝ) < 1/2048)
    (by norm_num : (1/2048:ℝ) < 1/1024)] with r hr using h a ha r hr

theorem swap_pair (hk : k ≠ 2) (a b : ℝ) :
    cube (Equiv.swap 2 k) (fun _ => true) ∘ pair k a b = pair k b a := by
  funext i j
  fin_cases i
  · simp [cube,pair]
  change (Stress.direction true:ℝ) *
    ((Pi.single 2 a : Point 2) (Equiv.swap 2 k j) + (Pi.single k b : Point 2) (Equiv.swap 2 k j)) =
      (Pi.single 2 b : Point 2) j + (Pi.single k a : Point 2) j
  by_cases hj : j = 2
  · subst j
    simp [Stress.direction,hk,hk.symm]
  by_cases he : j = k
  · subst j
    simp [Stress.direction,hk,hk.symm]
  simp [Equiv.swap_apply_of_ne_of_ne hj he,hj,he]

theorem Sample.reciprocal (h : Sample A k f) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Tendsto t u atTop) (hx : Scalar u t X) (hk : k ≠ 2) (z : ℝ) (hz : 0 < z) :
    f (z:ℂ) = f ((z:ℂ)⁻¹)/(z:ℂ)^6 := by
  have he := A.cubic ht hν hx ![none,none] (pair_injective hk one_pos z)
    (Equiv.swap 2 k) (fun _ => true)
  rw [swap_pair hk] at he
  rw [← Complex.ofReal_inv,h 1 one_pos z,h z hz z⁻¹,mul_inv_cancel₀ hz.ne',he,one_mul,
    one_pow,one_mul,Complex.ofReal_mul,Complex.ofReal_pow]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz.ne'))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
