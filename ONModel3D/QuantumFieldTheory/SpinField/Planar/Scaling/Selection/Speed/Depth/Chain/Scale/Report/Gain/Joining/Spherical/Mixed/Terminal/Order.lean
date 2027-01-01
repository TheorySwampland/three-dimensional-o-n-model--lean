module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Prune
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Track the entire destination envelope in source units. Sibling
envelopes are disjoint, and a child envelope fits inside the
hole of its registered parent. -/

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
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] {F : Frame κ}
    (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    {v w : Family} {q : Sphere} {c d : Point 2} {r s : ℝ}

def band (F : Frame κ) := F.protect * F.period

def Sleeve (F : Frame κ) (x : Item) (v : Family) :=
  Holds F x.center (band F * x.last F.ratio.val) v

variable {x y : Item} {n : ℕ}

omit [Fintype κ]

theorem band_ge (hf : Fit F) : F.protect ≤ band F :=
  le_mul_of_one_le_right hf.pos.le F.period_gt.le

theorem Sleeve.apart (hv : Sleeve F x v) (hw : Sleeve F y w)
    (h : Apart (band F) F.ratio.val x y) : Separate F v w :=
  Holds.separate hv hw h

theorem Sleeve.fits (hf : Fit F) (hv : Sleeve F x v)
    (h : Within (band F) F.ratio.val x (.inr (q.1,q.2,n))) :
    Fits F (pitch F q) v := by
  change radius (x.center-q.1) + band F * x.last F.ratio.val < q.2.val / band F at h
  have ht := h.trans_le (div_le_div₀ (pitch F q).2.property.le
    (pitch_range F q).1 hf.pos (band_ge hf))
  intro i
  rw [pitch_center]
  exact lt_of_le_of_lt (by linarith only [hv i,Mobius.radius_sub_le (v.2 i).center x.center q.1]) ht

theorem sleeve_chain (hf : Fit F) (q : Sphere) (n : ℕ)
    (h : Fits F (pitch F q) v) :
    Sleeve F (.inr (q.1,q.2,n)) (Flow.join (ring (pitch F q) (n+1)) v) := by
  have h₀ : F.protect * ((pitch F q).2.val * F.ratio.val^n) ≤
      band F * (q.2.val * F.ratio.val^n) := by
    rw [band,mul_assoc F.protect,← mul_assoc F.period]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pitch_range F q).2 (pow_nonneg F.ratio.property.le _)) hf.pos.le
  apply Holds.join
  · intro i
    change radius (q.1-q.1) + F.protect * ((pitch F q).2.val * F.ratio.val^n) ≤ _
    rw [sub_self,Mobius.Table.radius_zero,zero_add]
    exact h₀
  intro i
  refine (h i).le.trans ((div_le_self (pitch F q).2.property.le hf.one).trans ?_)
  exact le_trans ((le_mul_of_one_le_right (pitch F q).2.property.le
    (one_le_pow₀ F.ratio_ge)).trans (le_mul_of_one_le_left
      (mul_pos (pitch F q).2.property (pow_pos F.ratio.property _)).le hf.one)) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Recover strong sibling separation and parent containment from
the original protected placement. The ordinary forest is computed
with the smaller protection constant. -/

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

theorem shrink_inside (h : Fit F) (hi : Within (band F) F.ratio.val x y) :
    Within F.protect F.ratio.val x y := by
  have hu : y.hole (band F) ≤ y.hole F.protect := by
    cases y with
    | inl y => exact le_rfl
    | inr y => exact div_le_div_of_nonneg_left y.2.1.property.le h.pos (band_ge h)
  exact lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (band_ge h) (x.last_pos F.ratio_ge).le)) (hi.trans_le hu)

theorem retain (h : Fit F) (hf : Free (band F) F.ratio.val x y)
    (hi : Within F.protect F.ratio.val x y) :
    Within (band F) F.ratio.val x y := by
  rcases hf with ht|ht|ht
  · have he : Apart F.protect F.ratio.val x y := lt_of_le_of_lt
      (add_le_add (mul_le_mul_of_nonneg_right (band_ge h) (x.last_pos F.ratio_ge).le)
        (mul_le_mul_of_nonneg_right (band_ge h) (y.last_pos F.ratio_ge).le)) ht
    exact (Tree.exclusion h.one F.ratio_ge he hi).elim
  · exact ht
  exact ((Tree.smaller h.one F.ratio_ge hi).not_ge
    (Tree.smaller h.one F.ratio_ge (shrink_inside h ht)).le).elim

def Margin (F : Frame κ) (p : Diagram.Data s) :=
  ∀ i j, i ≠ j → Free (band F) F.ratio.val (Tree.item p i) (Tree.item p j)

theorem Margin.apart (hm : Margin F p) (h : Fit F)
    (hi : i ∈ children F.protect F.ratio.val p univ z)
    (hj : j ∈ children F.protect F.ratio.val p univ z) (hne : i ≠ j) :
    Apart (band F) F.ratio.val (Tree.item p i) (Tree.item p j) := by
  rcases hm i j hne with ht|ht|ht
  · exact ht
  · exact (children_incomparable hi hj ((Tree.item_within _ _).mp (shrink_inside h ht))).elim
  exact (children_incomparable hj hi ((Tree.item_within _ _).mp (shrink_inside h ht))).elim

theorem Margin.inside (hm : Margin F p) (h : Fit F)
    (hi : i ∈ children F.protect F.ratio.val p univ (some j)) :
    Within (band F) F.ratio.val (Tree.item p i) (Tree.item p j) := by
  have ht := (Tree.item_within i j).mpr (child_inside hi)
  refine retain h (hm i j ?_) ht
  rintro rfl
  exact lt_irrefl _ (Tree.smaller h.one F.ratio_ge ht)

theorem margin {g : Graph} {w : Atlas.Space} {d : ℝ} (hg : g.Protected d F.ratio.val)
    (hc : g.Clearance (d/2) F.ratio.val w) (hd : 16*band F ≤ d)
    (hw : ‖w‖ = 1) (h : Fit F) : Margin F (Tree.data (g.place w)) := by
  intro i j hn
  have h₀ := hg.legal hc hd (h.one.trans (band_ge h)) F.ratio_ge hw
  have h₁ := hg.legal hc ((mul_le_mul_of_nonneg_left (band_ge h) (by norm_num)).trans hd)
    h.one F.ratio_ge hw
  rw [Graph.placed,Graph.placed]
  exact h₀ ((g.indexing w F h h₁).ne hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
