module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Fee
import Mathlib.Tactic.Linarith

/-! A registered branch carries a local envelope for joining and
an occurrence in the full source for the single gap comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Speed.Depth.Radial.Magnetic.Word
open Diagram (Branch)
open Diagram.Forest (children children_incomparable child_inside)
variable {κ : Type} {F : Frame κ} {x y : Item} {s : Diagram.Shape}
    {p : Diagram.Data s} {z : Option (Branch s)} {i j : Branch s}

variable {v : Family} {K : ℝ} {q : Sphere} {n : ℕ}

def Contact (B K : ℝ) (v : Family) (y : Item) :=
  ∃ j, Attached K (v.2 j) y ∧
    radius (y.center-(v.2 j).center)+y.last B ≤ K*(v.2 j).last B

def Held (F : Frame κ) (x y : Item) :=
  radius (y.center-x.center)+F.protect*y.last F.ratio.val ≤ band F*x.last F.ratio.val

def At (F : Frame κ) (K : ℝ) (v : Family) (x y : Item) :=
  Held F x y ∧ Contact F.ratio.val K v y

theorem Held.apart {u v : Item} (hu : Held F x u) (hv : Held F y v)
    (he : Apart (band F) F.ratio.val x y) :
    Apart F.protect F.ratio.val u v := by
  have ht := Mobius.radius_sub_le x.center u.center y.center
  rw [radius_flip x.center u.center] at ht
  unfold Held at hu hv
  unfold Apart at he ⊢
  linarith only [ht,he,hu,hv,Mobius.radius_sub_le u.center v.center y.center]

theorem Held.fits (h : Fit F) (hy : Held F x y)
    (hx : Within (band F) F.ratio.val x (.inr (q.1,q.2,n))) :
    radius (y.center-(pitch F q).1)+F.protect*y.last F.ratio.val <
      (pitch F q).2.val / F.protect := by
  change radius (x.center-q.1) + band F * x.last F.ratio.val < q.2.val / band F at hx
  have ht := hx.trans_le (div_le_div₀ (pitch F q).2.property.le
    (pitch_range F q).1 h.pos (band_ge h))
  unfold Held at hy
  rw [pitch_center]
  linarith only [hy,ht,Mobius.radius_sub_le y.center x.center q.1]

theorem Held.parent (h : Fit F) (hy : Held F x y)
    (hx : Within (band F) F.ratio.val x (.inr (q.1,q.2,n))) :
    Held F (.inr (q.1,q.2,n)) y := by
  have ht := (hy.fits h hx).le.trans (div_le_self (pitch F q).2.property.le h.one)
  refine ht.trans ((pitch_range F q).2.trans ?_)
  have hw := le_mul_of_one_le_right q.2.property.le (one_le_pow₀ (n := n) F.ratio_ge)
  exact mul_le_mul (le_mul_of_one_le_left F.period_pos.le h.one)
    hw q.2.property.le (h.pos.le.trans (band_ge h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! The first scale of every retained exterior suffix is no smaller
than that of its source chain, and its last scale grows by at most
one period. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Speed.Depth.Radial.Magnetic.Word
open Diagram (Branch)
open Diagram.Forest (children children_incomparable child_inside)
variable {κ : Type} {F : Frame κ} {x y : Item} {s : Diagram.Shape}
    {p : Diagram.Data s} {z : Option (Branch s)} {i j : Branch s}

variable {v : Family} {K : ℝ} {q : Sphere} {n : ℕ}


theorem suffix (hf : Fit F) (hk : F.period ≤ K) {i : ℕ} (hi : i ≤ n)
    (hv : ∃ j, v.2 j = Sum.inr (q.1,q.2,n)) :
    All (At F K v (.inr (q.1,q.2,n)))
      (ring (Book.sphere F.ratio (pitch F q) i) (n+1-i)) := by
  obtain ⟨j,hj⟩ := hv
  rw [show n+1-i = (n-i)+1 by omega]
  intro a
  let r := (pitch F q).2.val
  let y : Item := .inr (q.1,(Book.sphere F.ratio (pitch F q) i).2,n-i)
  have he : y.last F.ratio.val = r * F.ratio.val^n := by
    change r * F.ratio.val^i * F.ratio.val^(n-i) = _
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hi]
  have hy : q.2.val ≤ y.first := (pitch_range F q).1.trans
    (le_mul_of_one_le_right (pitch F q).2.property.le (one_le_pow₀ F.ratio_ge))
  have hz : y.last F.ratio.val ≤ F.period*(q.2.val*F.ratio.val^n) := by
    rw [he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pitch_range F q).2 (pow_nonneg F.ratio.property.le _)
  have hk' := F.period_gt.le.trans hk
  have h₀ := le_mul_of_one_le_left y.first_pos.le hk'
  have hx : radius (y.center-q.1) = 0 := by
    change radius (q.1-q.1) = 0
    rw [sub_self,Mobius.Table.radius_zero]
  change At F K v (.inr (q.1,q.2,n)) y
  refine ⟨?_,j,?_⟩
  · change radius (y.center-q.1)+_ ≤ F.protect*F.period*(q.2.val*F.ratio.val^n)
    rw [hx,zero_add,mul_assoc F.protect F.period]
    exact mul_le_mul_of_nonneg_left hz hf.pos.le
  rw [hj]
  refine ⟨⟨hy.trans h₀,?_⟩,?_⟩
  · change radius (y.center-q.1)+y.first ≤ _
    rwa [hx,zero_add]
  change radius (y.center-q.1)+_ ≤ K*(q.2.val*F.ratio.val^n)
  rw [hx,zero_add]
  exact hz.trans (mul_le_mul_of_nonneg_right hk
    (mul_pos q.2.property (pow_pos F.ratio.property _)).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
