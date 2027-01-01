module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Distort
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Place both kinds of finite patterns in the destination chart
and decrease each unit by sixteen before rounding. Every new unit
remains comparable to the transformed pattern radius. -/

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

def site (p : Network.Flow.Pattern) (q : Sphere) (i : Fin p.size) := q.1 + q.2.val • p.point i

theorem site_dist (p : Network.Flow.Pattern) (q : Sphere) (i : Fin p.size) :
    radius (site p q i - q.1) = q.2.val * radius (p.point i) := by
  rw [site,add_sub_cancel_left,radius_smul q.2.property.le]

def Short (p : Network.Flow.Pattern) := ∀ i, radius (p.point i) < 4

theorem Short.close (h : Short p) (q : Sphere) (i : Fin p.size) : Close q (site p q i) := by
  rw [Close,site_dist,mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (h i).le q.2.property.le

def raw (z w : Atlas.Space) (τ : Spacing) (q : Sphere) (p : Network.Flow.Pattern) :=
  place z w (p.at τ q)

def paint (F : Frame κ) (z w : Atlas.Space) (τ : Spacing) (q : Sphere) (p : Network.Flow.Pattern) :=
  chart (snap F 16) (raw z w τ q p)

def pigment (F : Frame κ) (z w : Atlas.Space) (τ : Spacing) (q : Sphere)
    (p : Network.Flow.Pattern) (i : Fin p.size) :=
  snap F 16 (leg z w (site p q i,τ*q.2,p.color i))

theorem paint_item (F : Frame κ) (z w : Atlas.Space) (τ : Spacing) (q : Sphere)
    (p : Network.Flow.Pattern) (i : Fin p.size) :
    (paint F z w τ q p).2 i =
      .inl (change z w (site p q i),pigment F z w τ q p i,p.color i) := rfl

theorem raw_plain : Plain (raw z w τ q p) := fun _ => rfl

theorem paint_plain : Plain (paint F z w τ q p) := fun _ => rfl

theorem paint_tuned : F.Tuned (paint F z w τ q p) := by
  refine Chains.tuned ?_ _
  intro i hi
  exact (hi (raw_plain i)).elim

variable (he : Edge z w q) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hs : Short p)
include he hz hw hs

theorem pigment_range (F : Frame κ) (τ : Spacing) (i : Fin p.size) :
    4 * (pigment F z w τ q p i).val ≤ τ.val * (move z w q).2.val ∧
    τ.val * (move z w q).2.val ≤ 64 * F.period * (pigment F z w τ q p i).val := by
  have hb := snap_range F (show (0:ℝ) < 16 by norm_num) (leg z w (site p q i,τ*q.2,p.color i))
  let u := (pigment F z w τ q p i).val
  change 16*u ≤ (scale z w (site p q i)).val * (τ.val*q.2.val) ∧
      (scale z w (site p q i)).val * (τ.val*q.2.val) ≤ 16*F.period*u at hb
  have hd := he.unit hz hw (hs.close q i)
  have ht := (mul_pos τ.property q.2.property).le
  change 4*u ≤ τ.val*((scale z w q.1).val*q.2.val) ∧
    τ.val*((scale z w q.1).val*q.2.val) ≤ 64*F.period*u
  constructor <;> linarith only [hb.1,hb.2,mul_le_mul_of_nonneg_right hd.1 ht,
    mul_le_mul_of_nonneg_right hd.2 ht]

theorem paint_legal (h : Fit F) (hp : p.Clear F.protect τ) :
    Legal F.protect F.ratio.val (paint F z w τ q p).2 := by
  intro i j hij
  refine Or.inl ?_
  let c := (scale z w q.1).val
  let u := pigment F z w τ q p
  change F.protect * (u i).val + F.protect * (u j).val <
    radius (change z w (site p q i) - change z w (site p q j))
  have ha := he.pair hz hw (hs.close q i) (hs.close q j)
  have hd : radius (site p q i - site p q j) = q.2.val * radius (p.point i - p.point j) := by
    unfold site
    rw [add_sub_add_left_eq_sub,← smul_sub,radius_smul q.2.property.le]
  rw [hd] at ha
  have hr := mul_lt_mul_of_pos_left (hp i j hij) (move z w q).2.property
  have h₁ := mul_le_mul_of_nonneg_left (pigment_range he hz hw hs F τ i).1 h.pos.le
  have h₂ := mul_le_mul_of_nonneg_left (pigment_range he hz hw hs F τ j).1 h.pos.le
  change c * (q.2.val * radius (p.point i - p.point j)) ≤ _ at ha
  rw [← mul_assoc] at ha
  change (move z w q).2.val * radius (p.point i - p.point j) ≤ _ at ha
  linarith only [ha,hr,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Exact rescaling of a leg for the magnetic table. The collision
indicator is left unchanged. This also gives the same conversion for
the functional induced by an arbitrary change of chart. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
open Critical.Interaction (Kernel)
variable {κ : Type} {F : Frame κ} {δ r : ℝ}

def magnify (δ : ℝ) (t : Leg → Spacing) (x : Leg) := (x.2.1.val/(t x).val)^δ

theorem law_single (K : Kernel 2) (δ : ℝ) (x : Leg) (u : Spacing) :
    Same (Grade.law K δ) (token ℝ x) ((x.2.1.val/u.val)^δ • token ℝ (x.1,u,x.2.2)) := by
  intro a
  induction a using AddMonoidAlgebra.induction_on with
  | of m =>
    change Grade.law K δ ((AddMonoidAlgebra.single m (1:ℝ)) * token ℝ x) =
      Grade.law K δ ((AddMonoidAlgebra.single m (1:ℝ)) * _)
    rw [mul_smul_comm,map_smul]
    simp only [Grade.law,token,Cut.Free.token,AddMonoidAlgebra.single_mul_single,
      one_mul,Cut.Free.functional_single,Multiset.map_add,Multiset.map_singleton,
      Multiset.card_add,Multiset.card_singleton]
    split
    · have he : fieldAt δ x = (x.2.1.val/u.val)^δ • fieldAt δ (x.1,u,x.2.2) := by
        change x.2.1.val^δ • _ = (x.2.1.val/u.val)^δ • u.val^δ • _
        rw [smul_smul,← Real.mul_rpow (div_pos x.2.1.property u.property).le u.property.le,
          div_mul_cancel₀ _ u.property.ne']
      rw [encode_single,encode_single,one_smul,one_smul]
      simp only [Multiset.map_add,Multiset.map_singleton,Multiset.prod_add,
        Multiset.prod_singleton,he,mul_smul_comm,map_smul]
    rw [smul_zero]
  | add _ _ hx hy => rw [add_mul,add_mul,map_add,map_add,hx,hy]
  | smul _ _ hx => rw [smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,hx]

theorem law_changes (K : Kernel 2) (δ : ℝ) (t : Leg → Spacing) :
    Changes (Grade.law K δ) t (magnify δ t) :=
  fun x => law_single K δ x (t x)

theorem induced_changes (K : Kernel 2) (δ : ℝ) (t : Leg → Spacing) (z w : Atlas.Space) :
    Changes (induced (Grade.law K δ) z w) t (magnify δ t) := by
  intro x a
  rw [induced,LinearMap.comp_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply,map_mul (lift ℝ z w),map_mul (lift ℝ z w),map_smul (lift ℝ z w),lift_token,lift_token]
  have hh := law_single K δ (leg z w x) (scale z w x.1*t x) (lift ℝ z w a)
  have he : (leg z w x).2.1.val / (scale z w x.1*t x).val = x.2.1.val/(t x).val :=
    mul_div_mul_left _ _ (scale z w x.1).property.ne'
  rw [he] at hh
  exact hh

theorem magnify_bound (F : Frame κ) (hδ : 0 ≤ δ) (hr : 0 < r) (x : Leg) :
    ‖magnify δ (snap F r) x‖ ≤ (r * F.period)^δ := by
  have hp := div_pos x.2.1.property (snap F r x).property
  rw [magnify,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact Real.rpow_le_rpow hp.le ((div_le_iff₀ (snap F r x).property).mpr
    (snap_range F hr x).2) hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Read a placed leg pattern using one ordinary, legal, printed
word. No fitted separation is required before decreasing the units. -/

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

variable {J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    {χ : J →+ E} {b : Book κ} {v : Family}
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {C H a : ℝ} {U : Item → Prop} {t : Leg → Spacing} {m : Leg → J}

theorem Changes.word_eq (hm : Changes L t m) (hv : Plain v) :
    Same L (word J v) ((∏ i, factor m (v.2 i)) • word J (chart t v)) := by
  unfold word
  refine Same.product fun i _ => ?_
  have he := hv i
  change Same L (Network.Flow.Mark.token J (v.2 i).pin) (factor m (v.2 i) • Network.Flow.Mark.token J (edit t (v.2 i)).pin)
  generalize v.2 i = x at he ⊢
  cases x with
  | inl l => exact hm l
  | inr l => exact (Nat.succ_ne_zero _ he).elim

variable [Algebra ℝ J] [Fintype κ]

theorem Changes.plain (h : Fit F) (hc : Rate χ C a) (hH : 1 ≤ H)
    (hm : Changes L (snap F r) m) (hh : ∀ x, ‖χ (m x)‖ ≤ H)
    (hv : Legal F.protect F.ratio.val (chart (snap F r) v).2) (hp : Plain v)
    (hu : All U (chart (snap F r) v)) :
    Ticket b L D F χ C a U ((H*C)^v.1) (word J v) := by
  have ht : Chains F v := fun i hi => (hi (hp i)).elim
  have hp' : Plain (chart (snap F r) v) := fun i => (edit_marks _ _).trans (hp i)
  refine ⟨∏ i, factor m (v.2 i),_,hv,ht.tuned r,hu,?_,?_⟩
  · rw [b.plain L D h hv hp']
    exact hm.word_eq hp
  have hu' := hc.retune hH hh v (snap F r)
  rw [show fee (H*C) a v = (H*C)^v.1 by rw [fee,show count v.2 = 0 from
    sum_eq_zero fun i _ => hp i,pow_zero,mul_one]] at hu'
  exact hu'

theorem Changes.paint (he : Edge z w q) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hs : Short p) (h : Fit F) (hp : p.Clear F.protect τ)
    (hc : Rate χ C a) (hH : 1 ≤ H)
    (hm : Changes L (snap F 16) m) (hh : ∀ x, ‖χ (m x)‖ ≤ H)
    (hu : All U (paint F z w τ q p)) :
    Ticket b L D F χ C a U ((H*C)^p.size) (word J (raw z w τ q p)) :=
  hm.plain h hc hH hh (paint_legal he hz hw hs h hp) raw_plain hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
