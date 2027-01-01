module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Outer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Pack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The centrally truncated fields inherit the same wall charges as the
field with a hole at the second insertion. -/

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

namespace Window

variable (h : Window F R z f X Y B M J L P)

theorem positive (h : Window F R z f X Y B M J L P) :
    PositiveSource (field F R z f) B :=
  h.source.blank F (hole R) z

theorem center (hν : IsFreeBoundaryState betaChi F.ν) (ht : 10^6 ≤ exp F.t)
    (hρ : F.ρ ∈ Ioc (0:ℝ) (1/10^10)) (v : Window F R z f X Y B M J L P) :
    Center F (field F R z f) X B M J L := by
  refine ⟨v.positive,?_,v.large,v.unit,v.paid,?_⟩
  · exact (Frame.mass_mono hν hρ.1 v.positive.toCompactSource v.source.toCompactSource
      v.positive.nonneg (Frame.blank_le v.source.nonneg F (hole R) z)).trans v.mass
  intro s hs w hw D hd
  have e : Center.Window F s := ⟨ht,hs,hρ⟩
  have hx := Frame.band_sites (zero_lt_one.trans_le hs) hw (by linarith only [e.large])
    e.tolerance 0 (field F R z f)
  exact v.band s hs w hw D (hx.mono hd)

end Window

def region (F : Frame) (q : Price.Hole) (s : ℝ) := q.guard ∪ F.bandSites s 0

theorem vanishes (hk : 0 < hole R) {x : Point 2 → ℝ} {y : Point 2}
    (hy : dist y (F.position z) ≤ hole R) : field F R z x y = 0 := by
  rw [dist_eq_norm] at hy
  rw [field,Frame.blank,Pi.sub_apply,Frame.removed,Insertion.cut_one hk hy,mul_one,sub_self]

theorem blank_commute (F : Frame) (R s : ℝ) (z : Site) (f : Point 2 → ℝ) :
    F.removed s 0 (field F R z f) = F.blank (hole R) z (F.removed s 0 f) := by
  funext x
  simp only [field,Frame.blank,Frame.removed,Pi.sub_apply]
  ring

end Outer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
