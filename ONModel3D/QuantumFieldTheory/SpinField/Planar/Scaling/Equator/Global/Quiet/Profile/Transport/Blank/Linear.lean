module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Blank.Change
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A signed annular leg of small height next to a masked scalar. Keep both
the height and the full magnetic volume gain in the first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

open Insertion (Pricing Rate expense)
open Equator.Quiet.Profile.Price (Exponential Hole)
variable {P : Pricing F.ν B} {q₀ : Hole} {G : Point 2 → ℝ}

theorem paid_positive (hq : F.Fits q₀ (u/2)) (hr : F.Ready P u) (hf : PositiveSource f B)
    (hc : PositiveSource G B) (ha : Annular F u q₀.x G) :
    Paid (F.region q₀.x u) (F.site f) (F.mask u q₀.x f (q₀.value * F.field G))
      (P.A*q₀.charge*(expense (8*u)*P.C)) := by
  have hd := ha.covers hq hr.positive
  have hh := hr.segment le_rfl le_rfl hr.small
  refine (hq.mono (half_le_self hr.positive.le)).paid hr hf
    (Frame.covered_field hr.smooth hc.toCompactSource)
    (hd.field_support hr.smooth hc.toCompactSource) (fun D hi => ?_)
  exact (P.field.window rfl hr.smooth ⟨by linarith only [hr.positive],hr.small⟩
    (by linarith only [hh.large]) hh.local_size (hf.blank F u q₀.x) hc
    (hd.mono Finset.sdiff_subset) (hd.mono (Finset.sdiff_subset_sdiff hi q₀.core_subset))).linear

theorem paid_scaled (hq : F.Fits q₀ (u/2)) (hr : F.Ready P u) (hf : PositiveSource f B)
    (hc : CompactSource G) (ha : Annular F u q₀.x G) (he : 0 < e)
    (hG : ∀ x, G x ∈ Icc 0 (e*B)) :
    Paid (F.region q₀.x u) (F.site f) (F.mask u q₀.x f (q₀.value * F.field G))
      (e * (P.A*q₀.charge*(expense (8*u)*P.C))) := by
  have hg : PositiveSource (e⁻¹ • G) B := by
    refine ⟨⟨hc.integrable.smul _,hc.compact.smul_left (f := fun _ => e⁻¹)⟩,fun x => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul]
    exact ⟨mul_nonneg (by positivity) (hG x).1,(inv_mul_le_iff₀ he).mpr (hG x).2⟩
  have hv : Annular F u q₀.x (e⁻¹ • G) := fun x hx => ha x fun he =>
    hx (by rw [Pi.smul_apply,he,smul_zero])
  have ht := (paid_positive hq hr hf hg hv).smul e
  rw [Rigid.Special.Source.Deformation.field_scale,mul_smul_comm,Frame.mask_smul,
    smul_smul,mul_inv_cancel₀ he.ne',one_smul,abs_of_pos he] at ht
  exact ht

theorem paid_small (hq : F.Fits q₀ (u/2)) (hr : F.Ready P u) (hf : PositiveSource f B)
    (hc : CompactSource G) (ha : Annular F u q₀.x G) (he : 0 < e)
    (hG : ∀ x, |G x| ≤ B*e) :
    Paid (F.region q₀.x u) (F.site f) (F.mask u q₀.x f (q₀.value * F.field G))
      (3*e * (P.A*q₀.charge*(expense (8*u)*P.C))) := by
  let p x := |G x|
  have hp : CompactSource p := ⟨hc.integrable.abs,
    HasCompactSupport.of_support_subset_isCompact hc.compact fun x hx =>
      subset_tsupport _ (fun hn => hx (by unfold p; rw [hn,abs_zero]))⟩
  have hv : Annular F u q₀.x p := fun x hx => ha x fun he => hx (by unfold p; rw [he,abs_zero])
  have h₁ := paid_scaled hq hr hf hp hv he (fun x => ⟨abs_nonneg _,(hG x).trans_eq (mul_comm ..)⟩)
  have h₂ := paid_scaled hq hr hf (hp.sub hc) (hv.sub ha) (by positivity : 0 < 2*e)
    (fun x => ⟨sub_nonneg.mpr (le_abs_self _),by
      rw [Pi.sub_apply]
      unfold p
      linarith only [hG x,neg_le_abs (G x)]⟩)
  have ht := h₁.sub h₂
  rw [Frame.field_sub hr.smooth hp.integrable hc.integrable,mul_sub,Frame.mask_sub,
    sub_sub_cancel] at ht
  exact ht.mono (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
