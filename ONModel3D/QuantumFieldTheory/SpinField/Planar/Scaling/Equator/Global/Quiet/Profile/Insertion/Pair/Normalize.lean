module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The change of normalization from one shared hole is small
against the vacuum mean. No regularity of the external field is
needed for this term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Price (Paid)
open Rigid.Special.Source.Insertion (mean_sub mean_smul mass_pos)

open Critical NonGaussian MeasureTheory Construction.Mesh

variable {F : Frame} {B d : ℝ} {P : Pricing F.ν B} {f : Point 2 → ℝ}
    {z : Site} {X : Observable}

theorem Ready.paid_decrement (h : F.Ready P d) (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z d) (F.site f) (F.decrement (F.removed d z f)) (expense (8*d)*P.C) := by
  have hg := hf.removed F d z
  have hk := covers_removed h.smooth h.large (h.radius.trans h.room) z f
  have hb := decrement_bounded h.smooth hg.toCompactSource
  apply Paid.direct hb (hk.decrement_support h.smooth hg.toCompactSource)
  intro D hd
  have hh := h.segment le_rfl le_rfl h.small
  have hu := P.field.window rfl h.smooth ⟨by linarith only [h.positive],h.small⟩
    (by linarith only [hh.large]) hh.local_size hf hg hk (hk.mono hd)
  exact hu.first hb fun σ => (Price.increment_le hu.range
    (-F.field (F.removed d z f) σ)).trans_eq (by rw [abs_neg])

theorem mean_one (hw : IsBoundedObservable (F.weight f)) : F.mean f 1 = 1 := by
  simp only [mean,Gap.Pressure.tilted,Pi.one_apply,one_mul]
  exact div_self (mass_pos hw).ne'

theorem mask_mean_centered (hρ : 0 < F.ρ) (hf : PositiveSource f B)
    (hx : IsBoundedObservable X) (d : ℝ) (z : Site) :
    let m := ∫ σ, X σ ∂F.ν.toMeasure
    F.mean f (F.mask d z f X) - m =
      F.mean f (F.mask d z f (Grid.centered F.ν X)) +
        m * F.mean f (F.decrement (F.removed d z f)) := by
  intro m
  have hw := covered_weight hρ hf.toCompactSource
  have hg := hf.removed F d z
  have hk := covered_weight hρ (f := -F.removed d z f)
    ⟨hg.integrable.neg,hg.compact.neg⟩
  have he : Grid.centered F.ν X = X - m • (1 : Observable) := by
    funext σ
    simp [Grid.centered,m]
  have hm : IsBoundedObservable (m • F.weight (-F.removed d z f)) :=
    (IsBoundedObservable.of_continuous (continuous_const (y := m))).mul hk
  rw [he,mask_sub,mask_smul,show F.mask d z f 1 = F.weight (-F.removed d z f)
    by rw [mask,one_mul],mean_sub (X := F.mask d z f X) hw (hx.mul hk) hm,mean_smul,decrement_eq,
    mean_sub (Y := 1) hw hk (.of_continuous continuous_const),mean_one hw]
  ring

theorem Ready.normalization (h : F.Ready P d) (hν : IsFreeBoundaryState betaChi F.ν)
    (hf : PositiveSource f B) (hx : IsBoundedObservable X) (z : Site) :
    let m := ∫ σ, X σ ∂F.ν.toMeasure
    |F.mean f (F.mask d z f X) - m - F.mean f (F.mask d z f (Grid.centered F.ν X))| ≤
      |m| * (expense (8*d)*P.C) := by
  intro m
  rw [mask_mean_centered h.smooth hf hx,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (paid_mean hν h.smooth hf.toCompactSource hf.nonneg (h.paid_decrement hf z)) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
