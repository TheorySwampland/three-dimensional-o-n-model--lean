module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Printed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The inner pattern stays inside a single transformed radius. The
inverted pattern stays outside that radius. Both have a uniform
lower unit and room for the protection factor. -/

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

def Width (F : Frame κ) (τ : Spacing) (K : ℝ) : Prop :=
  64 * F.period ≤ K * τ.val

def Tame (F : Frame κ) (τ : Spacing) (p : Network.Flow.Pattern) :=
  p.Clear F.protect τ ∧ F.protect * τ.val < 1/4

def Low (p : Network.Flow.Pattern) := ∀ i, radius (p.point i) < 1/2

def High (p : Network.Flow.Pattern) := ∀ i, 2 < radius (p.point i) ∧ radius (p.point i) < 4

def Peg (F : Frame κ) (K : ℝ) (q : Sphere) (x : Item) :=
  q.2.val ≤ K*x.first ∧ F.protect*x.last F.ratio.val ≤ q.2.val/16

def Fore (F : Frame κ) (K : ℝ) (q : Sphere) (x : Item) :=
  Peg F K q x ∧ radius (x.center-q.1) ≤ q.2.val

def Aft (F : Frame κ) (K : ℝ) (q : Sphere) (x : Item) :=
  Peg F K q x ∧ q.2.val ≤ radius (x.center-q.1) ∧ radius (x.center-q.1) ≤ 8*q.2.val

theorem Low.short (hp : Low p) : Short p :=
  fun i => (hp i).trans (by norm_num)

theorem High.short (hp : High p) : Short p := fun i => (hp i).2

variable (he : Edge z w q) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : Fit F) (ht : Tame F τ p) (hk : Width F τ K)
include he hz hw h ht hk

theorem peg (hs : Short p) : All (Peg F K (move z w q)) (paint F z w τ q p) := by
  intro i
  obtain ⟨h₁,h₂⟩ := pigment_range he hz hw hs F τ i
  let u := pigment F z w τ q p i
  let r := (move z w q).2.val
  change r ≤ K*u.val ∧ F.protect*u.val ≤ r/16
  constructor
  · apply le_of_mul_le_mul_left _ τ.property
    have hb : 64 * F.period ≤ K * τ.val := hk
    exact h₂.trans ((mul_le_mul_of_nonneg_right hb u.property.le).trans_eq (by ring))
  have hv := mul_le_mul_of_nonneg_left h₁ h.pos.le
  have hu := mul_lt_mul_of_pos_right ht.2 (move z w q).2.property
  linarith only [hv,hu]

theorem fore (hp : Low p) : All (Fore F K (move z w q)) (paint F z w τ q p) := by
  intro i
  refine ⟨peg he hz hw h ht hk hp.short i,?_⟩
  have hu := (he.distance hz hw (hp.short.close q i)).2
  rw [site_dist p q i,← mul_assoc (scale z w q.1).val] at hu
  change _ ≤ 2*((move z w q).2.val * radius (p.point i)) at hu
  exact hu.trans (by
    linarith only [mul_lt_mul_of_pos_left (hp i) (move z w q).2.property])

theorem aft (hp : High p) : All (Aft F K (move z w q)) (paint F z w τ q p) := by
  intro i
  refine ⟨peg he hz hw h ht hk hp.short i,?_⟩
  obtain ⟨h₁,h₂⟩ := he.distance hz hw (hp.short.close q i)
  rw [site_dist p q i,← mul_assoc (scale z w q.1).val] at h₁ h₂
  change (move z w q).2.val * radius (p.point i) ≤ _ at h₁
  change _ ≤ 2*((move z w q).2.val * radius (p.point i)) at h₂
  let t := radius (change z w (site p q i) - change z w q.1)
  change (move z w q).2.val ≤ t ∧ t ≤ 8*(move z w q).2.val
  constructor
  · linarith only [h₁,mul_lt_mul_of_pos_left (hp i).1 (move z w q).2.property]
  linarith only [h₂,mul_lt_mul_of_pos_left (hp i).2 (move z w q).2.property]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Transfer the fit of the frame to every nonzero coefficient in
the two actual printed sums. -/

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

variable [Fintype κ] {b : Book κ}

theorem fitted_inner (h : Fit F) (e : F.ends = b.ends) (k : κ)
    (i : (b.inner k).support) :
    Tame F b.unit (Pattern.direct i.val) ∧ Low (Pattern.direct i.val) := by
  let a : Ends.Slot b.left b.right :=
    .inl ⟨i.val,Ends.support_book b.left k i.property⟩
  have hh := h.inner
  have hl := h.low
  have hu := h.tiny
  rw [e] at hh hl hu
  specialize hh (Fintype.equivFin _ a)
  have hm : Low (b.ends.inner (Fintype.equivFin _ a)) := hl _
  simp only [Book.ends,Ends.code,Equiv.symm_apply_apply] at hh hm
  exact ⟨⟨hh,hu⟩,hm⟩

theorem fitted_outer (h : Fit F) (e : F.ends = b.ends) (k : κ)
    (i : (b.outer k).support) :
    Tame F b.unit (Pattern.inverted i.val) ∧ High (Pattern.inverted i.val) := by
  let a : Ends.Slot b.left b.right :=
    .inr ⟨i.val,Ends.support_book b.right k i.property⟩
  have hh := h.outer
  have hl := h.high
  have hu := h.tiny
  rw [e] at hh hl hu
  specialize hh (Fintype.equivFin _ a)
  have hm : High (b.ends.outer (Fintype.equivFin _ a)) := hl _
  simp only [Book.ends,Ends.code,Equiv.symm_apply_apply] at hh hm
  exact ⟨⟨hh,hu⟩,hm⟩

def headCoeff (b : Book κ) (k : κ) (i : (b.inner k).support) := b.inner k i.val

def footCoeff (b : Book κ) (k : κ) (i : (b.outer k).support) :=
  b.outer k i.val * (i.val.val.scale b.base)⁻¹

variable (J : Type) [CommRing J] [Algebra ℝ J]

omit [Fintype κ] in
theorem lifted_front (b : Book κ) (k : κ) (z w : Atlas.Space) (q : Sphere) :
    lift J z w (b.front J q k) =
      ∑ i : (b.inner k).support, algebraMap ℝ J (headCoeff b k i) •
        word J (raw z w b.unit q (Pattern.direct i.val)) := by
  simp only [Book.front,map_sum,map_smul,lift_word,headCoeff,raw]

omit [Fintype κ] in
theorem lifted_rear (b : Book κ) (k : κ) (z w : Atlas.Space) (q : Sphere) :
    lift J z w (b.rear J q k) =
      ∑ i : (b.outer k).support, algebraMap ℝ J (footCoeff b k i) •
        word J (raw z w b.unit q (Pattern.inverted i.val)) := by
  simp only [Book.rear,map_sum,map_smul,lift_word,footCoeff,raw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
