module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Mask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bring two masks onto the same outer aperture. Their
sources can differ only on an annulus avoiding the inner guard.
This uses the actual lattice smoothed field throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_zero CompactSource PositiveSource)
open Stress.Fixed Decay

variable {F : Frame} {B r : ℝ} {p : Site} {f : Point 2 → ℝ} {a : Mask}

def residual (F : Frame) (a : Mask) (p : Site) (f : Point 2 → ℝ) :=
  f - removed F a p f

theorem scaled (hf : PositiveSource f B) {g : Point 2 → ℝ}
    (hc : Continuous g) (h : ∀ x, g x ∈ Icc (0:ℝ) 1) : PositiveSource (f*g) B := by
  have hb (x) : ‖g x‖ ≤ 1 := (Real.norm_of_nonneg (h x).1).trans_le (h x).2
  exact ⟨⟨hf.integrable.mul_bdd hc.aestronglyMeasurable (.of_forall hb),hf.compact.mul_right⟩,
    fun x => ⟨mul_nonneg (hf.range x).1 (h x).1,
      (mul_le_of_le_one_right (hf.range x).1 (h x).2).trans (hf.range x).2⟩⟩

theorem positive (F : Frame) (p : Site) (hf : PositiveSource f B) (ha : Shape r a) :
    PositiveSource (residual F a p f) B := by
  rw [show residual F a p f = f * (fun x => 1 - a (x-F.position p)) by
    funext x; simp [residual,removed,mul_sub]]
  exact scaled hf (continuous_const.sub (ha.continuous.comp (continuous_id.sub continuous_const)))
    fun x => ⟨sub_nonneg.mpr (ha.range _).2,sub_le_self _ (ha.range _).1⟩

theorem band (F : Frame) (p : Site) (f : Point 2 → ℝ) (ha : Shape r a) :
    F.band (r/8) (8*r) p (residual F a p f) = F.removed (8*r) p f - removed F a p f := by
  have hr := ha.pos
  funext x
  simp only [Frame.band,Frame.blank,Pi.sub_apply,Frame.removed,residual,removed]
  rcases le_or_gt ‖x-F.position p‖ (r/2) with h|h
  · rw [ha.inner _ h,cut_one (by positivity : 0 < 8*r) (by linarith only [hr,h] :
      ‖x-F.position p‖ ≤ 8*r)]
    ring
  rw [cut_zero (by positivity : 0 < r/8) (by linarith only [h] : 4*(r/8) ≤ ‖x-F.position p‖)]
  rcases le_or_gt ‖x-F.position p‖ (8*r) with hh|hh
  · rw [cut_one (by positivity : 0 < 8*r) hh]
    ring
  rw [ha.outer _ hh.le]
  ring

theorem difference (hρ : 0 < F.ρ) (hf : CompactSource f) (ha : Shape r a)
    (p : Site) (X : Observable) :
    masked F a p f X - F.mask (8*r) p f X =
      F.mask (8*r) p f (X * (F.weight (F.band (r/8) (8*r) p (residual F a p f))-1)) := by
  rw [band F p f ha]
  have he := Frame.field_sub hρ (hf.removed F (8*r) p).integrable (ha.compact hf F p).integrable
  have hn (g : Point 2 → ℝ) (σ) : F.field (-g) σ = -F.field g σ := by
    simp only [Frame.field,Pi.neg_apply,neg_mul,integral_neg]
  funext σ
  simp only [masked,Frame.mask,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,Frame.weight,hn,he]
  have hh : exp (F.field (F.removed (8*r) p f) σ - F.field (removed F a p f) σ) *
      exp (-F.field (F.removed (8*r) p f) σ) = exp (-F.field (removed F a p f) σ) := by
    rw [← exp_add]
    congr 1
    ring
  rw [← hh]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation
end
