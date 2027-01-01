module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Weight
import Mathlib.Tactic.Ring

/-! Transport a scalar probe to a distant wall with a known centered price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian Critical
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub mass_pos)
open Frame.Shell (δ)

namespace Transport

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p : Hole} {U R L A Q s : ℝ} {X : Observable}


open MeasureTheory Filter

def Last (F : Frame) (f : Point 2 → ℝ) (R H : ℝ) :=
  ∀ X : Observable, IsScalarProbe X →
    DependsOn X (box (Count.inner (exp F.t) R) : Set Site) →
    (∫ η, X η ∂F.ν.toMeasure) = 0 →
    |F.mean f (F.mask R 0 f X)| ≤ H * prediction X (Count.inner (exp F.t) R)

theorem masked (hρ : 0 < F.ρ) (hf : PositiveSource f B) (X : Observable) :
    F.mean f (F.mask R 0 f X) = Source.Expansion.raw F (F.blank R 0 f) X / F.mass f := by
  change Source.Expansion.raw F f (F.mask R 0 f X) / F.mass f = _
  congr 1
  apply integral_congr_ae
  filter_upwards with η
  have he : F.field (-F.removed R 0 f) η = -F.field (F.removed R 0 f) η := by
    simp only [Frame.field,Pi.neg_apply,neg_mul,integral_neg]
  simp only [Frame.mask,Pi.mul_apply,mul_assoc,Frame.weight,← exp_add,Frame.blank,
    Frame.field_sub hρ hf.integrable (hf.removed F R 0).integrable,
    Pi.sub_apply,he]
  rw [sub_eq_add_neg,add_comm]

structure Forecast (F : Frame) (w R s Q : ℝ) (X : Observable) : Prop where
  size : 5 ≤ Count.inner (exp F.t) w
  scalar : IsScalarProbe X
  sites : DependsOn X (box (Count.inner (exp F.t) w) : Set Site)
  zero : (∫ η, X η ∂F.ν.toMeasure) = 0
  nonneg : 0 ≤ Q
  value : ∀ u ∈ Icc w R, prediction X (Count.inner (exp F.t) u) ≤ Q*(R/u)^s

def spend {ν : Construction.Mesh.Grid.Law} (P : Pricing ν B) (L s d R H : ℝ) :=
  transferCost P.A ((P.C+L)*8^(3/4:ℝ)) s*d*R^3 + H

theorem Forecast.mean (h : Forecast F w R s Q X) (ha : Local F P f l R d L)
    (hw : l ≤ w) (hw' : w ≤ R) (hp : s ∈ Ico (0:ℝ) (9/4))
    (hH : 0 ≤ H) (ht : Last F f R H) :
    |F.mean f (F.mask w 0 f X)| ≤ spend P L s d R H * Q := by
  have hn := h.value _ ⟨hw',le_rfl⟩
  rw [div_self (zero_lt_one.trans_le ha.range).ne',one_rpow,mul_one] at hn
  have h₁ := ha.move hw hw' h.size h.scalar.bounded h.sites hp h.nonneg h.value
  have h₂ := ht X h.scalar (dependsOn_box_mono (inner_mono F.t hw') h.sites) h.zero
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans h₁)).trans
    ((add_le_add le_rfl (h₂.trans (mul_le_mul_of_nonneg_left hn hH))).trans_eq ?_)
  unfold spend
  ring

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
