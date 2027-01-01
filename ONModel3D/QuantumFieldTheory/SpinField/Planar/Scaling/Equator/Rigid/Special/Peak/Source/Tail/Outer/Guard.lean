module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Outer.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The prediction guard of the shifted scalar lies in the hole and
outside the small central box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)

variable {F : Frame} {f : Point 2 → ℝ} {z : Site} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {B M J L P k w R p C : ℝ}

namespace Outer

variable {s t : ℝ}

structure Placement (F : Frame) (R : ℝ) (z : Site) : Prop where
  smooth : F.ρ ∈ Ioc (0:ℝ) (1/10^10)
  length : 10^6 ≤ exp F.t
  radius : 10^8 ≤ R
  norm : R = ‖F.position z‖

namespace Placement

variable (d : Placement F R z)
include d

theorem positive : 1 ≤ hole R := (le_div_iff₀ (by norm_num : (0:ℝ) < 10^8)).mpr
  (by simpa only [one_mul] using d.radius)

theorem screen : Center.Window F (hole R) := ⟨d.length,d.positive,d.smooth⟩

theorem large : 5 ≤ index F R := by
  have h₁ := d.screen.inner.2.2
  unfold index
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [h₁,d.screen.large]

theorem fits {q : Price.Hole} (he : q.n = index F R) : F.Fits q (hole R) := by
  have h := d.screen.inner.2.1
  have ht : 8*(Count.inner (exp F.t) (hole R):ℝ) / exp F.t ≤ hole R/2 := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith only [h,d.screen.large]
  rw [Frame.Fits,he,index]
  linarith only [ht,d.screen.tolerance]

theorem far {q : Price.Hole} (he : q.n = index F R) (hx : q.x = z) :
    Disjoint q.guard (box (512*Center.pin F)) := by
  refine Finset.disjoint_left.mpr fun w hw hy => ?_
  have hh := (d.fits he).close hw
  rw [hx] at hh
  have hp : ‖F.position w‖ ≤ 1 := by
    rw [Frame.position_norm,div_le_iff₀ (exp_pos _)]
    rw [mem_box_norm] at hy
    push_cast at hy
    linarith only [hy,d.screen.pin_bound,d.length]
  have hc := dist_triangle (F.position z) (F.position w) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (F.position z),← d.norm] at hc
  unfold hole at hh
  linarith only [hc,hp,hh,d.radius,d.smooth.1,exp_pos (-F.t)]

theorem covers {q : Price.Hole} (he : q.n = index F R) (hx : q.x = z)
    (hs : 1 ≤ s) (hw : w ∈ Icc s (2*s)) (f : Point 2 → ℝ) :
    F.CoversField (F.band s w 0 (field F R z f)) (region F q s \ q.guard) := by
  have e : Center.Window F s := ⟨d.length,hs,d.smooth⟩
  have ht := Frame.band_sites (zero_lt_one.trans_le hs) hw (by linarith only [e.large])
    e.tolerance 0 (field F R z f)
  intro x h y hy
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (ht x h y hy),fun hg => h ?_⟩
  have hz := (d.fits he).close hg
  rw [hx] at hz
  have ho : dist x (F.position z) ≤ hole R := by
    rw [dist_comm] at hy
    refine (dist_triangle x (F.position y) _).trans ?_
    linarith only [hy,hz]
  have hv := vanishes (x := f) (zero_lt_one.trans_le d.positive) ho
  simp only [Frame.band,Frame.blank,Pi.sub_apply,Frame.removed,hv,zero_mul,sub_self]

end Placement

end Outer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
