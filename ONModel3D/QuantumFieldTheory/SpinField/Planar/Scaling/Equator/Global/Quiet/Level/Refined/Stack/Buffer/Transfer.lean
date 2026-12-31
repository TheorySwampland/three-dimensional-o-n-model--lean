module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Definition
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The inverse support reading is Lipschitz on its image. This controls the
pushforward on every measurable set, including the exceptional set of the bill. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer

open Set Filter MeasureTheory Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Latitude (widths)
open Strong.Hinge (arc zone Display Paid Priced Average)
open scoped ENNReal RealInnerProductSpace

variable {K C : ℝ} {κ : ℝ → ℝ} {P : ℝ → ℝ → Prop}

theorem Ready.map_le (h : Ready K κ) (hk : 0 < K) :
    (volume.restrict widths).map κ ≤ ENNReal.ofReal K • (volume : Measure ℝ) := by
  have hi : InjOn κ widths := by
    intro r hr s hs he
    have hs' := (h.2 r hr).2 s hs
    rw [he,sub_self,abs_zero,mul_zero] at hs'
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hs')
  have hm : AEMeasurable κ (volume.restrict widths) :=
    h.1.aemeasurable measurableSet_Ioo
  refine Measure.le_iff.mpr fun S hs => ?_
  let T := κ ⁻¹' S ∩ widths
  let g := Function.invFunOn κ widths
  have gl (x : ℝ) (hx : x ∈ T) : g (κ x) = x := hi.leftInvOn_invFunOn hx.2
  have hg : LipschitzOnWith K.toNNReal g (κ '' T) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [gl x hx,gl y hy,Real.dist_eq,Real.dist_eq,Real.coe_toNNReal K hk.le]
    exact (h.2 x hx.2).2 y hy.2
  have hd := hg.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real,ENNReal.rpow_one] at hd
  rw [Measure.map_apply_of_aemeasurable hm hs,Measure.restrict_apply'
    (show MeasurableSet widths from measurableSet_Ioo),_root_.smul_apply,smul_eq_mul]
  refine (measure_mono (show T ⊆ g '' (κ '' T) from
    fun x hx => ⟨κ x,⟨x,hx,rfl⟩,gl x hx⟩)).trans (hd.trans ?_)
  exact mul_le_mul_of_nonneg_left (measure_mono (show κ '' T ⊆ S from
    image_subset_iff.mpr inter_subset_left)) bot_le

theorem Ready.transfer (h : Ready K κ) (hk : 0 < K) (hp : Average P C) :
    ∃ b : ℝ → ℝ, IntegrableOn b widths ∧ (∀ r, 0 ≤ b r) ∧
      (∫ r in widths, b r) ≤ K*C ∧ ∀ᵐ r ∂volume.restrict widths, P (κ r) (b r) := by
  obtain ⟨β,hm,hi,hn,hb,ha⟩ := hp
  have he := h.map_le hk
  have hw : AEMeasurable κ (volume.restrict widths) :=
    h.1.aemeasurable measurableSet_Ioo
  have hs := hi.smul_measure (ENNReal.ofReal_ne_top (r := K))
  refine ⟨β ∘ κ,(integrable_map_measure hm.aestronglyMeasurable hw).mp
    (hs.mono_measure he),fun _ => hn _,?_,?_⟩
  · simp only [Function.comp_apply]
    rw [← integral_map hw hm.aestronglyMeasurable]
    refine (integral_mono_measure he (Eventually.of_forall hn) hs).trans ?_
    rw [integral_smul_measure,ENNReal.toReal_ofReal hk.le,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hb hk.le
  have hag := ae_of_ae_map hw ((Measure.ae_smul_measure ha
    (ENNReal.ofReal K)).filter_mono (ae_mono he))
  filter_upwards [hag,ae_restrict_mem (μ := volume) (show MeasurableSet widths from
    measurableSet_Ioo)] with r hr hs'
  exact hr (h.2 r hs').1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer
end
