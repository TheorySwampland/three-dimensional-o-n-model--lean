module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Image.Word
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # The letter report is an Lᵖ contraction after domination

Sum the word estimates before letting the cube grow. The private
probabilities partition unity sample by sample, so no factor indexed
by the cube size remains in the bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology RealInnerProductSpace Classical ENNReal
open Filter Image

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {μ : FieldLaw 2} {m : ℕ} {Δ a κ : ℝ} {K : Channel (width m) A}
    {q : Letters A} {W : Reader A} {H : Field 2 → ℝ} {V : Field 2 → A → ℝ} {p : ℕ}

theorem Report.bound {hk : K.push q = q} {F : LocalTest.regular hk}
    (h : Report μ W F.val H V) (hw : Realizes μ Δ K q W a) (hp : 2 ≤ p)
    (hκ : 0 < κ) (hb : ∀ ω b, κ ≤ (W.law ω).mass b)
    (hH : MemLp H p μ.toMeasure)
    (hV : ∀ b, MemLp (fun ω => V ω b) p μ.toMeasure) :
    lpNorm F.val p q.toMeasure ≤
      lpNorm H p μ.toMeasure + κ⁻¹ * lpNorm (Variation V) p μ.toMeasure := by
  have hp₁ : 1 ≤ p := by omega
  have hg := majorant_mem hH hV κ
  have hn := majorant_nonneg H V hκ
  have hi : Integrable (fun ω => majorant H V κ ω ^ p) μ.toMeasure := by
    simpa only [Real.norm_of_nonneg (hn _)] using hg.integrable_norm_pow'
  have hu (S : Finset Site) (hs : 0 ∈ S) :
      eLpNorm ((source hk).localize S F.val) p q.toMeasure ≤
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
  have ht : Tendsto (fun n => (source hk).localize (cubes.box n) F.val) atTop (𝓝 F.val) :=
    F.property.1.1
  obtain ⟨m,hm⟩ := cubes.cover {0}
  have he : eLpNorm F.val p q.toMeasure ≤ eLpNorm (majorant H V κ) p μ.toMeasure := by
    refine eLpNorm_le_of_tendstoInMeasure ?_ (tendstoInMeasure_of_tendsto_Lp ht)
      (fun _ => (Lp.memLp _).aestronglyMeasurable)
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hu _ (Finset.singleton_subset_iff.mp (hm.trans (cubes.increase hn)))
  rw [← toReal_eLpNorm]
  refine (ENNReal.toReal_mono hg.eLpNorm_ne_top he).trans ?_
  change lpNorm (|H| + κ⁻¹ • Variation V) p μ.toMeasure ≤ _
  refine (lpNorm_add_le hH.abs (by exact_mod_cast hp₁)).trans_eq ?_
  rw [lpNorm_abs hH.aestronglyMeasurable,lpNorm_const_smul]
  change _ + ‖κ⁻¹‖ * _ = _
  rw [Real.norm_of_nonneg (inv_pos.mpr hκ).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
