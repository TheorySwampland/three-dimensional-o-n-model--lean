module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Approximation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure.Cumulant.Bound

/-! Individual derivatives of each real Laplace germ bound all fixed polynomial fourth moments uniformly. No common neighborhood over the tests is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Multiple.Expansion.Window
open Equator.Quiet.Sphere.Probe (abs_product_le_power_sum)
open scoped Topology

variable {I : Type*} {l : Filter I} {P : I → FieldLaw 2} {G : I → Reference.Source}

def PowerBound (l : Filter I) (G : I → Reference.Source) : Prop :=
  ∀ f n, ∃ C : ℝ, ∀ᶠ i in l, iteratedDeriv (n*2) (G i f) 0 ≤ C


private theorem product_bound {g : Reference.Source} (h : Reference.Generates g Q)
    {n : ℕ} (hn : 0 < n) (f : Fin n → SpinTest 2) :
    |mixedMoment Q f| ≤ ∑ j, (1 + iteratedDeriv (n*2) (g (f j)) 0) := by
  let Y (j : Fin n) (ω : Field 2) := 1 + (ω (f j))^(n*2)
  have hi (j) : Integrable (fun ω => (ω (f j))^(n*2)) Q.toMeasure := by
    simpa only [Fin.prod_const] using products h (n*2) (fun _ => f j)
  have hY (j) : Integrable (Y j) Q.toMeasure := (integrable_const _).add (hi j)
  calc
    _ ≤ ∫ ω, ∑ j, Y j ω ∂Q.toMeasure := by
      refine abs_integral_le_integral_abs.trans (integral_mono (products h n f).abs
        (integrable_finsetSum _ (fun j _ => hY j)) ?_)
      intro ω
      refine (abs_product_le_power_sum hn (fun j => ω (f j))).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [show Y j ω = 1 + ((ω (f j))^n)^2 by unfold Y; rw [pow_mul],← sq_abs,abs_pow]
      nlinarith only [sq_nonneg (|ω (f j)|^n - 1),sq_nonneg (|ω (f j)|^n)]
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => hY j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold Y
      rw [integral_add (integrable_const _) (hi j),h.moment]
      simp

variable (h : ∀ᶠ i in l, Reference.Generates (G i) (P i)) (hb : PowerBound l G)
include h hb

theorem mixed_bound (n : ℕ) (f : Fin n → SpinTest 2) :
    ∃ C : ℝ, ∀ᶠ i in l, |mixedMoment (P i) f| ≤ C := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨1,.of_forall fun i => by simp [mixedMoment]⟩
  choose C hC using fun j => hb (f j) n
  refine ⟨∑ j, (1+C j),?_⟩
  filter_upwards [h,eventually_all.mpr hC] with i hi hi'
  exact (product_bound hi hn f).trans (Finset.sum_le_sum fun j _ => add_le_add le_rfl (hi' j))

theorem table_bound {ι : Type} [Fintype ι] (A : Table ι) :
    ∃ C : ℝ, ∀ᶠ i in l, (∫ ω, A.value ω ∂(P i).toMeasure) ≤ C := by
  choose C hC using fun j => mixed_bound h hb _ (A.term j).tests
  refine ⟨∑ j, |A.coeff j| * C j,?_⟩
  filter_upwards [h,eventually_all.mpr hC] with i hi hi'
  rw [Table.expectation (products hi)]
  refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hi' j) (abs_nonneg _)

theorem fourth : Fourth l P := by
  intro w
  let A := tables w
  obtain ⟨C,hC⟩ := table_bound h hb ((A.join A).join (A.join A))
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  filter_upwards [hC] with i hi
  rw [Table.fourth_join]
  exact hi.trans (le_max_right _ _)

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
