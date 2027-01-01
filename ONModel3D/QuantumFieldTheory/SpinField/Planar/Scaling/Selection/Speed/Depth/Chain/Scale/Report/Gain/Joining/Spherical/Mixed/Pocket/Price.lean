module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Arity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Induct on the number of descendants, changing charts only at
selected cuts. The charge for those cuts is additive on disjoint
regions and never counts a descendant twice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal Diagram.Forest
open Speed.Depth.Radial.Magnetic.Word
open Real (exp)
variable {κ J E : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [SeminormedAddCommGroup E]
    (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    {F : Frame κ} {χ : J →+ E} {g : Graph} {w t : Atlas.Space}
    {d K H M C a P δ s η : ℝ}

local notation "σ" => form (kinds (g.place w))
local notation "p" => Tree.data (g.place w)
local notation "underAt" => Diagram.BranchInside F.protect F.ratio.val (p)
local notation "kids" => children F.protect F.ratio.val (p) univ
variable {i j : Diagram.Branch (form (kinds (g.place w)))}
    {l : Diagram.Chain (form (kinds (g.place w)))}
    {o : Option (Diagram.Branch (form (kinds (g.place w))))}

local notation "ic" => g.index w
local notation "n₀" => (σ).2.2 l
local notation "z₀" => g.patch w l
local notation "q₀" => Prod.snd (g.initial w) l
local notation "dst" => move (z₀) t (q₀)
local notation "L₀" => induced L (z₀) w
local notation "L₁" => induced L t w
local notation "price₀" => enough F K M C H P a δ
local notation "base₀" => g.debit w F (price₀) a
local notation "below" => g.below w F l
local notation "count₀" => g.choices w F
local notation "old" => g.input w b L D F l
local notation "ready" => Record b (L₁) D F χ C a g t d s (16*K) (charge K δ)
local notation "cost₀" => Cost b L D F χ w K C H M a P δ
local notation "full" => Domain g F d (16*K) s
local notation "task" => portal b L D F.ratio (q₀) w (z₀) t (pitch F (dst)) (n₀+1)

variable [NormedSpace ℝ E]

set_option maxHeartbeats 1400000 in
theorem resolve (h : Setup g w F d) (hm : full) (c : cost₀)
    (i : Diagram.Branch (σ)) (ht : Target g w F t i) :
    Selects χ (lift J w t (g.branch w b L D F i)) ((ready) ((ic) i) ((base₀) i))
      ((count₀) i) := by
  have ha := one_lt_two.trans_le (Book.bound h.fit)
  have hp := zero_lt_one.trans_le (c.rate.large.trans c.base)
  generalize he : (subtree F.protect F.ratio.val (p) univ i).card = n
  induction n using Nat.strong_induction_on generalizing i t with
  | ind n ih =>
    cases i with
    | inl i => exact atom b L D h c i ht
    | inr l =>
      have hg (z) (hz : ∀ i ∈ (g.below w F l), Target g w F z i) :=
        group b L D h c (o := some (.inr l)) hz (fun j hj =>
          ih _ ((child_subtree_card_lt ha h.fit.ratio hj).trans_eq he) j (hz j hj) rfl)
      have h₁ := hg t (fun _ hj => ht.next h.fit hj)
      have h₂ := hg (g.patch w l) (fun _ hj => Or.inr ⟨l,rfl,child_inside hj⟩)
      rw [Graph.branches h.fit h.legal,Graph.debit_chain h.fit h.legal]
      refine pair ?_ (expansion b L D h hm ht) (fun k hk => pass b L D h hm c ht k hk h₂ true)
        (fun k hk => pass b L D h hm c ht k hk h₂ false)
      refine h₁.along (packet b (induced L t w) D F.ratio (pitch F (move (g.patch w l) t ((g.initial w).2 l))) ((σ).2.2 l+1)) (fun y hy => ?_)
      exact uncut b L D h ht c.rate (by linarith only [c.enough,F.period_gt]) c.base
        (prod_nonneg fun _ _ => (Graph.debit_pos hp c.rate.positive _).le) hy

set_option maxHeartbeats 950000 in
theorem root (h : Setup g w F d) (hm : full) (c : cost₀) :
    Selects χ (g.state w b L D F)
      (Bundle b L D F χ C a g w d s (16*K) (charge K δ) (ic) (g.rootsAt w F)
        ((price₀)^g.word.1 * a^count g.word.2))
      (∏ j, (1+2*((g.word.2 j).marks:ℝ))) := by
  have hu := group b L D h c (t := w) (o := none) (fun _ _ => Or.inl rfl)
    (fun i _ => resolve b L D h hm c i (Or.inl rfl))
  have he : induced L w w = L := by
    apply LinearMap.ext; intro x
    rw [induced,LinearMap.comp_apply,AlgHom.toLinearMap_apply,diagonal]
  rw [diagonal,he] at hu
  rw [Graph.original,← Graph.forest h.fit h.legal,← Graph.debit_total h.fit h.legal]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! The ordinary magnetic estimate controls a mixed family with
arbitrary descendant charts. There is one full gap and one final
exterior gap. The constants do not depend on the number of changes
of chart. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal Diagram.Forest
open Speed.Depth.Radial.Magnetic.Word
open Real (exp)
variable {κ J E : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [SeminormedAddCommGroup E]
    (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    {F : Frame κ} {χ : J →+ E} {g : Graph} {w t : Atlas.Space}
    {d K H M C a P δ s η : ℝ}

local notation "σ" => form (kinds (g.place w))
local notation "p" => Tree.data (g.place w)
local notation "underAt" => Diagram.BranchInside F.protect F.ratio.val (p)
local notation "kids" => children F.protect F.ratio.val (p) univ
variable {i j : Diagram.Branch (form (kinds (g.place w)))}
    {l : Diagram.Chain (form (kinds (g.place w)))}
    {o : Option (Diagram.Branch (form (kinds (g.place w))))}

local notation "ic" => g.index w
local notation "n₀" => (σ).2.2 l
local notation "z₀" => g.patch w l
local notation "q₀" => Prod.snd (g.initial w) l
local notation "dst" => move (z₀) t (q₀)
local notation "L₀" => induced L (z₀) w
local notation "L₁" => induced L t w
local notation "price₀" => enough F K M C H P a δ
local notation "base₀" => g.debit w F (price₀) a
local notation "below" => g.below w F l
local notation "count₀" => g.choices w F
local notation "old" => g.input w b L D F l
local notation "ready" => Record b (L₁) D F χ C a g t d s (16*K) (charge K δ)
local notation "cost₀" => Cost b L D F χ w K C H M a P δ
local notation "full" => Domain g F d (16*K) s
local notation "task" => portal b L D F.ratio (q₀) w (z₀) t (pitch F (dst)) (n₀+1)

variable [NormedSpace ℝ E] {V ε : ℝ}

set_option maxHeartbeats 1050000 in
theorem price (h : Setup g w F d) (hm : full) (c : cost₀) (hε : 0 < ε)
    (hv : ∀ v, Route F.ratio.val (16*K) (g.place w) v →
      gaps v.2 (breadth F.ratio.val v.2) ≤ V) :
    ‖χ (g.value w b L D F)‖ ≤
      ((1+2/ε)^g.word.1 * exp (ε*count g.word.2)) *
      (((price₀)^g.word.1 * a^count g.word.2 * exp (charge K δ*g.gap s)) * (P*exp (δ*V))) := by
  obtain ⟨y,⟨T,hT,hy⟩,ho⟩ := root b L D h hm c L
  refine ho.trans (mul_le_mul (arity hε g.word) ?_ (norm_nonneg _) (by positivity))
  have hs := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hT.covered.bound hT.valid s) c.nonneg)
  have hc := zero_lt_one.trans_le (c.rate.large.trans c.base)
  have ha := c.rate.positive
  have hr := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ (price₀)^g.word.1 * a^count g.word.2 by positivity)
  refine (hy.mono hr (V := Contact F.ratio.val (16*K) (g.place w)) ?_).finish c.rate
    c.exterior c.pos c.exponent (fun _ _ => trivial) hv
  rintro x ⟨i,_,hi⟩
  exact hi.1.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
