module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Meter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Enclose the distant mask and its changing band before coupling them
to the central charge. The band price is allowed to tend to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

namespace Meter

variable {N : ℕ} (h : Meter F R z f X Y B M J L P H) (d : Outer.Placement F R z)
include h d

theorem spectator (ha : Price.Rate A) (hs : 1 ≤ s) (hw : t ∈ Icc s (2*s)) :
    ∃ I : Finset Site, Disjoint I (box (512*Center.pin F)) ∧
      Paid I (F.site (F.removed s 0 (field F R z f)))
        (shift z Y * Center.extra F (field F R z f) s t) (A*P*(H*s^(-5/4:ℝ))) := by
  let q : Price.Hole := ⟨z,index F R,Y,d.large,h.distant.reading.bounded,h.support⟩
  have hi := d.covers (q := q) rfl rfl hs hw f
  have e : Center.Window F s := ⟨d.length,hs,d.smooth⟩
  have hf := h.positive
  have hk := hf.band F 0 (zero_lt_one.trans_le hs) hw.1
  have hb : IsBoundedObservable (Center.extra F (field F R z f) s t) :=
    (Frame.covered_weight d.smooth.1 hk.toCompactSource).sub (.of_continuous continuous_const)
  have ht : DependsOn (Center.extra F (field F R z f) s t) (↑(Outer.region F q s \ q.guard) : Set Site) :=
    fun _ _ g => congrArg (fun x => x-1) (hi.weight_support d.smooth.1 hk.integrable g)
  have hu : ∀ x ∈ q.guard, F.site (F.removed s 0 (field F R z f)) x = 0 := by
    rw [blank_commute]
    exact (d.fits (q := q) rfl).blank_zero d.smooth.1 (zero_lt_one.trans_le d.positive)
  refine ⟨Outer.region F q s,Finset.disjoint_union_left.mpr ⟨d.far rfl rfl,e.outside⟩,?_⟩
  have hh := ha.paid (I := Outer.region F q s) (M := H*s^(-5/4:ℝ)) q Finset.subset_union_left
    (Frame.site_nonneg d.smooth.1 (hf.removed F s 0).nonneg) hu hb ht
    (fun S hS => h.light s hs t hw _ (hi.mono (Finset.sdiff_subset_sdiff hS q.core_subset)))
  have hl := h.nonneg
  have hp := zero_lt_one.trans_le hs
  exact hh.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.price ha.pos.le)
    (mul_nonneg (hl) (by positivity)))

theorem pair_bound (ha : Price.Rate A) (hc : Shield.Packing D N) (hn : N ≤ Center.pin F)
    (hν : IsFreeBoundaryState betaChi F.ν) (hs : 1 ≤ s) (hw : t ∈ Icc s (2*s)) :
    |Source.Expansion.raw F (F.removed s 0 (field F R z f))
      (X * (shift z Y * Center.extra F (field F R z f) s t))| ≤
      D*M*(A*P*(H*s^(-5/4:ℝ)))*J := by
  have e : Center.Window F s := ⟨d.length,hs,d.smooth⟩
  obtain ⟨I,hI,hi⟩ := spectator h d ha hs hw
  have hf := h.positive.removed F s 0
  have hp := hc.mul hn (Frame.site_nonneg d.smooth.1 hf.nonneg) e.center hI (h.paid s hs) hi
  have hm := Frame.paid_mean hν d.smooth.1 hf.toCompactSource hf.nonneg hp
  have hj := (h.toWindow.center hν d.length d.smooth).mass_bound hν d.smooth.1 s
  have h₁ := zero_lt_one.trans_le
    (Frame.mass_one hν d.smooth.1 hf.toCompactSource hf.nonneg)
  change |Source.Expansion.raw _ _ _ / F.mass _| ≤ _ at hm
  rw [abs_div,abs_of_pos h₁,div_le_iff₀ h₁] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hj hp.nonneg)


end Meter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
