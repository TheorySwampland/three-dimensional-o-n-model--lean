module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Integral.Observer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Gradient.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Deformation.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A supported signed field gets exponential control on its own amplitude
scale, using two positive windows in the same punctured graph. -/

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

open Equator.Quiet.Profile.Price (Exponential envelope Hole)
open Insertion (Pricing expense)
variable {P : Pricing F.ν B} {G : Point 2 → ℝ} {q₀ : Hole}

theorem rescale_window {A : Site → ℝ} (h : Exponential I A ((2/e) • X) r C)
    (hx : IsBoundedObservable X) (he : e ∈ Ioc (0:ℝ) 1) :
    Exponential I A ((2:ℝ) • X) e C := by
  have hp := he.1
  refine ⟨he,hx.smul _,(Price.mean_mono _ _ (Price.envelope_bounded (hx.smul _) _)
    (Price.envelope_bounded h.bounded _) ?_).trans h.bound⟩
  intro σ
  simp only [envelope,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by positivity : 0 < 2/e)]
  rw [← mul_assoc,mul_comm (2/e),mul_assoc]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((le_div_iff₀ h.range.1).mpr (mul_le_of_le_one_right zero_le_two h.range.2)) (by positivity))

theorem normalized_window (h : F.Ready P u) (hf : PositiveSource f B)
    (he : e ∈ Ioc (0:ℝ) 1) (hc : CompactSource G)
    (hG : ∀ x, G x ∈ Icc 0 (e/2*B)) (hg : F.CoversField G (F.region z u))
    (hi : F.CoversField G I) :
    Exponential I (F.site f) ((2:ℝ) • F.field G) e P.C := by
  refine rescale_window (r := expense (8*u)) ?_ (Frame.covered_field h.smooth hc) he
  rw [← Rigid.Special.Source.Deformation.field_scale]
  have hp := he.1
  have hh := h.segment le_rfl le_rfl h.small
  refine P.field.window (z := z) rfl h.smooth ⟨by linarith only [h.positive],h.small⟩
    (by linarith only [hh.large]) hh.local_size hf ?_ ?_ ?_
  · refine ⟨⟨hc.integrable.smul _,hc.compact.smul_left (f := fun _ => 2/e)⟩,fun x => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul]
    refine ⟨mul_nonneg (by positivity) (hG x).1,?_⟩
    exact (mul_le_mul_of_nonneg_left (hG x).2 (by positivity : 0 ≤ 2/e)).trans_eq (by
      field_simp)
  · exact fun x hx => hg x (fun ha => hx (by rw [Pi.smul_apply,ha,smul_zero]))
  exact fun x hx => hi x (fun ha => hx (by rw [Pi.smul_apply,ha,smul_zero]))

theorem signed_window (h : F.Ready P u) (hf : PositiveSource f B)
    (he : e ∈ Ioc (0:ℝ) 1) (hc : CompactSource G)
    (hG : ∀ x, |G x| ≤ B*(e/4)) (hg : F.CoversField G (F.region z u))
    (hi : F.CoversField G I) :
    Exponential I (F.site f) (F.field G) e (P.C+P.C) := by
  let p x := |G x|
  have hp : CompactSource p := ⟨hc.integrable.abs,
    HasCompactSupport.of_support_subset_isCompact hc.compact fun x hx =>
      subset_tsupport _ (fun hn => hx (by unfold p; rw [hn,abs_zero]))⟩
  have t (g : Point 2 → ℝ) (hb : CompactSource g) (hm : ∀ x, g x ∈ Icc 0 (e/2*B))
      (hz : ∀ x, G x = 0 → g x = 0) :=
    normalized_window h hf he hb hm (z := z)
      (fun x hx => hg x (fun ha => hx (hz x ha))) (I := I)
      (fun x hx => hi x (fun ha => hx (hz x ha)))
  have ha := t p hp (fun x => ⟨abs_nonneg _,by
    unfold p
    linarith only [hG x,abs_nonneg (G x)]⟩) (fun _ ha => by unfold p; rw [ha,abs_zero])
  have hb := t (p-G) (hp.sub hc) (fun x => ⟨sub_nonneg.mpr (le_abs_self _),by
    rw [Pi.sub_apply]
    unfold p
    linarith only [hG x,neg_le_abs (G x)]⟩)
    (fun _ ha => by unfold p; rw [Pi.sub_apply,ha,abs_zero,sub_zero])
  have ht := ha.sub hb (Frame.covered_field h.smooth hp)
    (Frame.covered_field h.smooth (hp.sub hc))
  rw [Frame.field_sub h.smooth hp.integrable hc.integrable,sub_sub_cancel] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
