module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Native
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Remain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Finish
import Mathlib.Tactic.Linarith

/-! Every interior label covers an original sphere in the same
unit, or is within a bounded number of its own units of one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


open Speed.Depth.Radial.Magnetic.Word
open Stress.Geometry (radius_smul)
variable {κ : Type} {F : Frame κ} {τ : Spacing} {p : Network.Flow.Pattern}

variable {K : ℝ} {x₀ : Item}

variable {B K₀ : ℝ} {u : Sphere} {v : Family} {i n : ℕ}

variable {g : Graph} {S : ℝ} {y₀ : Item}

structure SpanAt (F : Frame κ) (q u : Sphere) (i : ℕ) : Prop where
  center : u.1 = q.1
  lower : q.2.val * F.ratio.val^i ≤ u.2.val
  upper : u.2.val ≤ F.period * (q.2.val*F.ratio.val^i)

theorem SpanAt.low (hu : SpanAt F q u i) : q.2.val ≤ u.2.val :=
  (le_mul_of_one_le_right q.2.property.le (one_le_pow₀ F.ratio_ge)).trans hu.lower

theorem SpanAt.high (hu : SpanAt F q u i) (hi : i ≤ n) :
    u.2.val ≤ F.period * (q.2.val*F.ratio.val^n) :=
  hu.upper.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ F.ratio_ge hi) q.2.property.le) F.period_pos.le)

theorem SpanAt.before (F : Frame κ) (q : Sphere) (i : ℕ) :
    SpanAt F q (Book.sphere F.ratio q i) i :=
  ⟨rfl,le_rfl,le_mul_of_one_le_left (Book.sphere F.ratio q i).2.property.le F.period_gt.le⟩

def Trace (g : Graph) (z : Atlas.Space) (K : ℝ) (x : Item) :=
  ∃ j, g.initialScale j ≤ K*x.first ∧
    dist (Atlas.chart z x.center) (g.point j) + x.first ≤ K*x.first

def Origin (g : Graph) (z : Atlas.Space) (q : Sphere) :=
  ∃ j, g.point j = Atlas.chart z q.1 ∧ g.initialScale j ≤ q.2.val

theorem Origin.trace (ho : Origin g z q) (hs : q.2.val ≤ K*x₀.first)
    (hd : radius (x₀.center-q.1)+x₀.first ≤ K*x₀.first) : Trace g z K x₀ := by
  obtain ⟨j,hj,hj'⟩ := ho
  refine ⟨j,hj'.trans hs,?_⟩
  rw [hj]
  exact (add_le_add (Atlas.chart_short ..) le_rfl).trans hd

def Padded (F : Frame κ) (g : Graph) (z : Atlas.Space) (K : ℝ) (q : Sphere) (x : Item) :=
  Trace g z K x ∧ radius (x.center-q.1) + F.protect*x.last F.ratio.val ≤ q.2.val/2

def InteriorAt (F : Frame κ) (g : Graph) (z : Atlas.Space) (K : ℝ) (q : Sphere) (x : Item) :=
  Trace g z K x ∧ radius (x.center-q.1) + F.protect*x.last F.ratio.val ≤ 9*q.2.val

theorem Aft.padded (ha : Aft F K₀ u x₀) (hy : Padded F g z K u y₀) :
    Apart F.protect F.ratio.val x₀ y₀ := by
  have hh := Mobius.radius_sub_le x₀.center y₀.center u.1
  unfold Apart
  linarith only [hh,ha.1.2,ha.2.1,hy.2,show 0 < u.2.val from u.2.property]

theorem Aft.trace (h : Fit F) (hu : SpanAt F q u i) (ho : Origin g z q)
    (hk : 9*K₀ ≤ K) (ha : Aft F K₀ u x₀) :
    InteriorAt F g z K u x₀ := by
  have ht := mul_le_mul_of_nonneg_right hk x₀.first_pos.le
  have hd : radius (x₀.center-q.1) ≤ 8*u.2.val := by rw [← hu.center]; exact ha.2.2
  refine ⟨ho.trace ?_ ?_,?_⟩
  · linarith only [ht,ha.1.1,hu.low,show 0 < u.2.val from u.2.property]
  · have hl := le_mul_of_one_le_left (x₀.last_pos F.ratio_ge).le h.one
    linarith only [hd,ht,ha.1.1,ha.1.2,x₀.first_le F.ratio_ge,hl,show 0 < u.2.val from u.2.property]
  linarith only [ha.1.2,ha.2.2,show 0 < u.2.val from u.2.property]

theorem Padded.fills (hy : Padded F g z K u y₀) : InteriorAt F g z K u y₀ :=
  ⟨hy.1,hy.2.trans (by linarith only [show 0 < u.2.val from u.2.property])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Enclose the unaltered chain prefix and the rounded interior in
half of the rear radius. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


open Speed.Depth.Radial.Magnetic.Word
open Stress.Geometry (radius_smul)
variable {κ : Type} {F : Frame κ} {τ : Spacing} {p : Network.Flow.Pattern}

variable {K : ℝ} {x₀ : Item}

variable {B K₀ : ℝ} {u : Sphere} {v : Family} {i n : ℕ}

variable {g : Graph} {S : ℝ} {y₀ : Item}

def TinyAt (F : Frame κ) (g : Graph) (z : Atlas.Space) (K : ℝ) (q : Sphere) (x : Item) :=
  Trace g z K x ∧ radius (x.center-q.1) + F.protect*x.last F.ratio.val < q.2.val/F.protect

theorem TinyAt.padded (h : Fit F) (hu : SpanAt F q u i)
    (hx : TinyAt F g z K q x₀) : Padded F g z K u x₀ := by
  refine ⟨hx.1,?_⟩
  rw [hu.center]
  exact hx.2.le.trans (div_le_div₀ u.2.property.le hu.low two_pos (Book.bound h))

theorem chain_prefix (h : Fit F) (hu : SpanAt F q u i) (ho : Origin g z q) (hk : 1 ≤ K) :
    All (Padded F g z K u) (ring q i) := by
  intro j
  cases i with
  | zero => exact Fin.elim0 j
  | succ n =>
    change Padded F g z K u (.inr (q.1,q.2,n))
    have hu' := hu.lower
    rw [pow_succ,← mul_assoc] at hu'
    have hb : 2 * F.protect ≤ F.ratio.val :=
      le_trans (by nlinarith only [h.protect]) h.ratio.le
    have hz := mul_le_mul_of_nonneg_left hb
      (mul_pos q.2.property (pow_pos F.ratio.property n)).le
    refine ⟨ho.trace (le_mul_of_one_le_left q.2.property.le hk) ?_,?_⟩
    · change radius (q.1-q.1) + q.2.val ≤ K*q.2.val
      rw [sub_self,Mobius.Table.radius_zero,zero_add]
      exact le_mul_of_one_le_left q.2.property.le hk
    change radius (q.1-u.1) + F.protect*(q.2.val * F.ratio.val^n) ≤ _
    rw [hu.center,sub_self,Mobius.Table.radius_zero]
    linarith only [hu',hz]

theorem snap_trace (x : Item)
    (hx : ∃ j, g.point j = Atlas.chart z x.center ∧ g.initialScale j ≤ x.first)
    (hk : 16*F.period ≤ K) : Trace g z K (edit (snap F 16) x) := by
  have hp : 1 ≤ K := by linarith only [hk,F.period_gt]
  obtain ⟨j,hj,hj'⟩ := hx
  refine ⟨j,hj'.trans ?_,?_⟩
  · cases x with
    | inl l =>
      exact (snap_range F (by norm_num : (0:ℝ) < 16) l).2.trans
        (mul_le_mul_of_nonneg_right hk (snap F 16 l).property.le)
    | inr v => exact le_mul_of_one_le_left v.2.1.property.le hp
  rw [edit_center,hj,dist_self,zero_add]
  exact le_mul_of_one_le_left (Item.first_pos _).le hp

theorem rounded (h : Fit F) (hv : Fits F q v)
    (ht : ∀ i, ∃ j, g.point j = Atlas.chart z (v.2 i).center ∧ g.initialScale j ≤ (v.2 i).first)
    (hk : 16*F.period ≤ K) :
    All (TinyAt F g z K q) (chart (snap F 16) v) := by
  intro i
  refine ⟨snap_trace _ (ht i) hk,?_⟩
  change radius ((edit (snap F 16) (v.2 i)).center - q.1) +
    F.protect*(edit (snap F 16) (v.2 i)).last F.ratio.val < _
  rw [edit_center]
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((snap_smaller F (by norm_num : (1:ℝ) ≤ 16)).last _ _) h.pos.le)) (hv i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! The rear words, the chain prefix, and every magnetic leg in
the interior now use one ordinary table estimate. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


open Speed.Depth.Radial.Magnetic.Word
open Stress.Geometry (radius_smul)
variable {κ : Type} {F : Frame κ} {τ : Spacing} {p : Network.Flow.Pattern}

variable {K : ℝ} {x₀ : Item}

variable {J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    [Algebra ℝ J] [Fintype κ]
    {χ : J →+ E} {b : Book κ} {v : Family}
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {C H M a : ℝ} {U : Item → Prop} {m : Leg → J}

variable {g : Graph} {u : Sphere} {K₀ : ℝ} {i : ℕ} {x y : Space J}
    {V W : Item → Prop} {s : ℝ}

theorem Pays.mul_ticket (hx : Pays b L D F χ C a U r x) (hy : Ticket b L D F χ C a V s y)
    (h : Fit F) (hc : Rate χ C a)
    (he : ∀ i j, U i → V j → Apart F.protect F.ratio.val i j)
    (h₁ : ∀ i, U i → W i) (h₂ : ∀ i, V i → W i) :
    Pays b L D F χ C a W (r*s) (x*y) :=
  hx.along (LinearMap.mulRight J y) fun _ hi => hi.mul hy h hc he h₁ h₂

theorem Changes.body (h : Fit F) (hc : Rate χ C a) (hH : 1 ≤ H)
    (hm : Changes L (snap F 16) m) (hh : ∀ x, ‖χ (m x)‖ ≤ H)
    (hv : Legal F.protect F.ratio.val v.2) (ht : Chains F v)
    (ht' : ∀ i, ∃ j, g.point j = Atlas.chart z (v.2 i).center ∧ g.initialScale j ≤ (v.2 i).first)
    (hf : Fits F q v) (hq : OnGrid F q) (ho : Origin g z q)
    (hu : SpanAt F q u i) (hk : 16*F.period ≤ K) :
    Ticket b L D F χ C a (Padded F g z K u) (C*a^i*fee (H*C) a v)
      (b.packet L D F.ratio q (b.state L D F v) i) := by
  refine (hm.ticket h hc (by norm_num) hH hh hv ht (rounded h hf ht' hk)).packet h hc hq i
    (fun _ hx => hx.2) ?_ (fun _ hx => hx.padded h hu)
  exact chain_prefix h hu ho (by linarith only [hk,F.period_gt])

theorem Pays.inner (h : Fit F) (hc : Rate χ C a)
    (ho : Origin g z q) (hu : SpanAt F q u i) (hk : 9*K₀ ≤ K)
    (hx : Pays b L D F χ C a (Aft F K₀ u) r x)
    (hy : Ticket b L D F χ C a (Padded F g z K u) s y) :
    Pays b L D F χ C a (InteriorAt F g z K u) (r*s) (x*y) :=
  hx.mul_ticket hy h hc (fun _ _ h₁ h₂ => h₁.padded h₂)
    (fun _ hi => hi.trace h hu ho hk) (fun _ hi => hi.fills)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
