module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Report

/-!
# A product test controls every joint test

One copy of the insertion is used to form the signed output density.
Against a second copy every section kernel is a separate test, bounded
by its cut cost times the local change of input law. The latter factors
are integrated on the input sections without taking their suprema.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Joint

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] (c : K → Channel I)

variable {W F H : Table I}

def reverseReport (W F : Table I) (b : I → Circle) :=
  average W fun a => F a * route c a b

theorem continuous_reverse (hW : Continuous W) (hf : Continuous F) :
    Continuous (reverseReport c W F) := by
  have hc : Continuous (fun p : (I → Circle) × (I → Circle) =>
      F p.2 * route c p.2 p.1 * W p.2) :=
    ((hf.comp continuous_snd).fun_mul ((route_cont c).comp continuous_swap)).fun_mul
      (hW.comp continuous_snd)
  apply Continuous.div_const
  exact continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun b a => F a * route c a b * W a) isCompact_univ hc.continuousOn
    fun _ z _ hz => (hz (Set.mem_univ z)).elim)

theorem report_swap (hW : Continuous W) (hf : Continuous F) :
    average W (fun a => F a * report c W F a) =
      average W (fun b => F b * reverseReport c W F b) := by
  let L (a b : I → Circle) := F a * (F b * route c a b * W b) * W a
  have hc : Continuous (Function.uncurry L) :=
    ((hf.comp continuous_fst).fun_mul
      (((hf.comp continuous_snd).fun_mul (route_cont c)).fun_mul
        (hW.comp continuous_snd))).fun_mul (hW.comp continuous_fst)
  have hs := integral_integral_swap (f := L) (μ := XY.product I) (ν := XY.product I)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  have ha (a : I → Circle) : (∫ b, L a b ∂XY.product I) =
      F a * (∫ b, F b * route c a b * W b ∂XY.product I) * W a := by
    simp only [L, integral_mul_const, integral_const_mul]
  have hb (b : I → Circle) : (∫ a, L a b ∂XY.product I) =
      F b * (∫ a, F a * route c a b * W a ∂XY.product I) * W b := by
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun a => ?_)
    dsimp only [L]
    ring
  simp_rw [ha, hb] at hs
  simp only [average, report, reverseReport, ← mul_div_assoc, div_mul_eq_mul_div, integral_div, hs]

/-- The tests can vary freely on the entire output section of each arm. -/
def Separate (W F : Table I) (d : ℝ) : Prop :=
  ∀ g : K → Table I, (∀ k, Continuous (g k)) → (∀ k, Reads (g k) (c k).outer) →
    (∀ k z, |g k z| ≤ 1) →
      |average W (fun z => F z * ∏ k, g k z)| ≤ d

variable {c} {d : ℝ}

theorem Separate.reverse_le (h : Separate c W F d) (b : I → Circle) :
    |reverseReport c W F b| ≤ d * (cost c * sourceRatio c b) := by
  let D (k : K) := (c k).cost * (c k).ratio b
  let g (k : K) (a : I → Circle) := (c k).kernel a b / D k
  have hp (k : K) : 0 < D k := mul_pos (c k).cost_pos ((c k).positive_ratio.pos b)
  have hc (k : K) : Continuous (g k) :=
    ((c k).continuous_kernel.comp (continuous_id.prodMk continuous_const)).div_const _
  have hd (k : K) : Reads (g k) (c k).outer :=
    fun a z haz => congrArg (· / D k) ((c k).reads_kernel b a z haz)
  have hu (k : K) (a : I → Circle) : |g k a| ≤ 1 := by
    unfold g
    rw [abs_of_pos (div_pos ((c k).kernel_pos a b) (hp k)), div_le_one (hp k)]
    exact (c k).kernel_le a b
  have he (a : I → Circle) : route c a b = (∏ k, g k a) * ∏ k, D k := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => (div_mul_cancel₀ _ (hp k).ne').symm
  have ha : reverseReport c W F b = average W (fun a => F a * ∏ k, g k a) * ∏ k, D k := by
    simp only [reverseReport, average, he, ← mul_assoc,
      mul_right_comm _ (∏ k, D k), integral_mul_const, div_mul_eq_mul_div]
  rw [ha, abs_mul, abs_of_pos (Finset.prod_pos fun k _ => hp k), cost, sourceRatio,
    ← Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (h g hc hd hu) (Finset.prod_pos fun k _ => hp k).le

theorem Split.joint_bound (hs : Split c W F) (h : Separate c W F d)
    (hh : Continuous H) (hu : Reads H (outputs c)) (hb : ∀ z, |H z| ≤ 1) :
    average W (fun z => F z * H z) ^ 2 ≤
      d * cost c * average W (fun z => |F z| * sourceRatio c z) := by
  refine (hs.square_le hh hu hb).trans ?_
  rw [report_swap c hs.positive.cont hs.test]
  refine (le_abs_self _).trans <| hs.positive.abs_le
    (hs.test.fun_mul (continuous_reverse c hs.positive.cont hs.test))
    (hs.test.abs.fun_mul (positive_ratio c).cont) fun z => ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (h.reverse_le z) (abs_nonneg _)).trans_eq ?_
  ring

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
