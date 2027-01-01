module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the physical counterterm and the actual scalar chain to pay for opening a proportional hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall

open MeasureTheory Real Set Stress.Fixed NonGaussian
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Selection.Observation.Estimate.Single (spin)

open Expansion (Schedule)
open Equator.Quiet.Profile.Insertion.Frame (RadiusBound)
open Equator.Quiet.Profile.Count (inner)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}
    {F : Frame} {S : Schedule F.ν B} {n : ℕ} {a l q x r : ℝ}
    {f ω : Point 2 → ℝ} {z : Site}

def restoring (S : Schedule ν B) :=
  Frame.restoreUnit S.P S.T S.C S.K S.H S.σ S.D (1/4) (μ S.T) δ

def scalar (S : Schedule ν B) := 64^4*S.C*(μ S.T)^(-(3+1/4:ℝ))

def mask (F : Frame) (b : ℝ) (f : Point 2 → ℝ) := F.mask b 0 f (shift 0 F.A)

theorem Room.restore (h : Room F S n l r) (hl : F.Ready S.P l)
    (h₀ : Cloud.Slice F S.C a q x l) (hq : q ≤ S.σ/2) (hq' : q ≤ 1/4)
    (hf : PositiveSource f B) (hh : Cloud.Regular f 0 S.σ S.H (μ S.T*r))
    (hc : |F.correction 1 0 ω/a| ≤ S.D) :
    ∃ E, Paid (F.region 0 (δ*r)) (F.site f)
      (F.insert l 0 f ω - mask F (μ S.T*r) f) E ∧
      RadiusBound r (restoring S * a) (-(3/4+1/4)) E := by
  have c := h₀.chain S.T
  have hs : 8*(δ*r) ≤ 1 := by linarith only [h.within,h.order,h.upper,width_small]
  have hu := (h.le.trans h.within).trans h.mem.2
  have hd := (c.slice (le_refl l) hu).restore hl (ratio _ _) hs S.exponent hq h₀.sign
    h₀.scale h₀.small S.edge S.pos hf S.holder (z := 0)
    (by rw [Frame.position_zero]; exact hh) ω ⟨le_rfl,h.aperture⟩
  have hu' := h₀.error
  rw [abs_div,abs_of_pos h₀.size,div_le_iff₀ h₀.size] at hc
  have hb := c.count_bound h.mem (μ_top _) h.aperture (by norm_num : (0:ℝ) < 1/4)
    hq' ((exp_le_exp.mpr (by linarith only [h₀.sign] : -x ≤ -(x/8))).trans hu') hc
  have hC := (c _ ⟨h.aperture,hu⟩ _ ⟨le_rfl,by linarith only [h.lower]⟩).cost
  exact ⟨_,hd,Frame.restore_bound h.mem δ_mem (μ_mem _) hq' (by norm_num)
    hu' S.field hC S.pos S.holder S.exponent.1 hb⟩

theorem Room.scalar (h : Room F S n l r) (hl : F.Ready S.P l)
    (h₀ : Cloud.Slice F S.C a q x l) (hq : q ≤ 1/4)
    (hf : PositiveSource f B) :
    let A := S.P.A * prediction F.A (inner (exp F.t) (μ S.T*r))
    Paid (F.region 0 (δ*r)) (F.site f) (mask F (μ S.T*r) f) A ∧
    RadiusBound r (S.P.A * (Wall.scalar S * a)) (-(3+1/4)) A := by
  have hu := (h.le.trans h.within).trans h.mem.2
  have c := h₀.chain S.T _ ⟨h.aperture,hu⟩ _ ⟨le_rfl,by linarith only [h.lower]⟩
  have ht := c.prepared
  have he := hl.extend h.aperture h.thin
  exact ⟨(he.paid_terminal le_rfl h.thin hf ht.scalar.bounded ht.inner_scalar 0).extend
    (F.region_mono 0 h.le),(c.scalar_bound h.mem (μ_top _) hq).left S.P.wall.pos.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
