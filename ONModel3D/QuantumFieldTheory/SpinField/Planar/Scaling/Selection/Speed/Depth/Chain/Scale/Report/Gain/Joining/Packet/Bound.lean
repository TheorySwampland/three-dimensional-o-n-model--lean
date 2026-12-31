module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Excise.Projection
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Bound the full Hilbert reading by its report after summing the finite words. Positivity and totality of cylinders suffice for passage to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Letter.Packet.Field
open Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology RealInnerProductSpace Classical ENNReal
open Filter Letter.Packet.Field.Image

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {μ : FieldLaw 2} {m : ℕ} {Δ a κ : ℝ} {K : Channel (width m) A}
    {q : Letters A} {W : Reader A} {H : Field 2 → ℝ} {V : Field 2 → A → ℝ} {p : ℕ}

theorem bound (hk : K.push q = q) {F : Hilbert q}
    (h : Report μ W F H V) (hw : Realizes μ Δ K q W a) (hp : 2 ≤ p)
    (hκ : 0 < κ) (hb : ∀ ω b, κ ≤ (W.law ω).mass b)
    (hH : MemLp H p μ.toMeasure)
    (hV : ∀ b, MemLp (fun ω => V ω b) p μ.toMeasure) :
    lpNorm F p q.toMeasure ≤
      lpNorm H p μ.toMeasure + κ⁻¹ * lpNorm (Variation V) p μ.toMeasure := by
  have hp₁ : 1 ≤ p := by omega
  have hg := majorant_mem hH hV κ
  have hn := majorant_nonneg H V hκ
  have hi : Integrable (fun ω => majorant H V κ ω ^ p) μ.toMeasure := by
    simpa only [Real.norm_of_nonneg (hn _)] using hg.integrable_norm_pow'
  have hu (S : Finset Site) (hs : 0 ∈ S) :
      eLpNorm ((source hk).localize S F) p q.toMeasure ≤
        eLpNorm (majorant H V κ) p μ.toMeasure := by
    rw [Sample.localize_apply,Sample.projection,LocalTest.table_moment _ _ _ _ hp₁,
      hg.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast (show p ≠ 0 by omega)) (by simp),
      ENNReal.toReal_natCast]
    simp only [Real.rpow_natCast,Real.norm_of_nonneg (hn _)]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ =>
      mul_nonneg ((source hk).positive S x).le (pow_nonneg (norm_nonneg _) _)) ?_ (by positivity))
    refine (Finset.sum_le_sum fun x _ => word_power h hw hk hp₁ hκ hb hg S hs x).trans_eq ?_
    rw [← integral_finsetSum _ (fun x _ =>
      weighted_integrable (weight_measurable W S x) (weight_bounds W S x) hi)]
    simp only [← Finset.sum_mul,weight_total,one_mul]
  have ht : Tendsto (fun n => (source hk).localize (box n) F) atTop (𝓝 F) :=
    Carrier.full_localize (Reverse.positive hk) F
  have he : eLpNorm F p q.toMeasure ≤ eLpNorm (majorant H V κ) p μ.toMeasure := by
    refine eLpNorm_le_of_tendstoInMeasure ?_ (tendstoInMeasure_of_tendsto_Lp ht)
      (fun _ => (Lp.memLp _).aestronglyMeasurable)
    filter_upwards [StatisticalMechanics.eventually_subset_box {0}] with n hn
    exact hu _ (Finset.singleton_subset_iff.mp hn)
  rw [← toReal_eLpNorm]
  refine (ENNReal.toReal_mono hg.eLpNorm_ne_top he).trans ?_
  change lpNorm (|H| + κ⁻¹ • Variation V) p μ.toMeasure ≤ _
  refine (lpNorm_add_le hH.abs (by exact_mod_cast hp₁)).trans_eq ?_
  rw [lpNorm_abs hH.aestronglyMeasurable,lpNorm_const_smul]
  change _ + ‖κ⁻¹‖ * _ = _
  rw [Real.norm_of_nonneg (inv_pos.mpr hκ).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
