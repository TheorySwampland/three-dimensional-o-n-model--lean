module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.SealAt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Uncut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Merge
import Mathlib.Tactic.Linarith

/-! Every true mixed branch now has a linear expansion with its
children read in one of two charts. No assumption connects the poles
of an ancestor and its children. -/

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

omit [Fintype κ] in
theorem Setup.home (h : Setup g w F d) :
    Marking F g (z₀) ((ic) (.inr l)) (q₀) (n₀) := by
  have hd : 2 ≤ d := by linarith only [h.deep]
  refine Marking.of_site hd (g.unit _) ?_ (Pocket.home ..)
  exact (mul_le_mul_of_nonneg_right (by linarith only [hd] : d/2 ≤ d)
    (Graph.final_pos F.ratio_ge _).le).trans (h.original _)

omit [Fintype κ] in
theorem Setup.guard (b : Book κ) (h : Setup g w F d) (hm : full)
    (ht : Target g w F t (.inr l)) (k : ℕ) (hk : k < n₀+1) :
    Clear b t (z₀) (Book.sphere F.ratio (pitch F (dst)) k) := by
  have he := ((h.portal hm ht).edge (g.unit _) (ht.norm h.norm) (Nat.le_of_lt_succ hk)).2
  intro i y j
  apply he.domain (ht.norm h.norm)
  exact (High.short (Pattern.inverted_high y.val)).close _ j

set_option maxHeartbeats 1050000 in
theorem expansion (h : Setup g w F d) (hm : full)
    (ht : Target g w F t (.inr l)) (O : Space J →ₗ[J] J) :
    O (lift J w t (g.branch w b L D F (.inr l))) =
      O (packet b (L₁) D F.ratio (pitch F (dst)) (n₀+1) (lift J w t (old))) +
      ∑ k ∈ range (n₀+1), (O (task k true (lift J w (z₀) (old))) -
        O (task k false (lift J w (z₀) (old)))) := by
  have h₁ := h.clear.allows h.original h.deep F.ratio_ge ((ic) (.inr l))
  have h₂ := (ht.sight h).allows h.original h.deep F.ratio_ge
  unfold Graph.Allows at h₁ h₂
  rw [← Graph.native] at h₁ h₂
  rw [Graph.branch_chain _ _ _ _ _ _ h.fit]
  refine translate b L D F.ratio (q₀) (show ‖z₀‖ = 1 from g.unit _) h.norm
    (ht.norm h.norm) F.ratio_ge h₁ h₂ _ (Setup.guard b h hm ht)
    (old) (Graph.reverse_input b L D h.clear h.original h.strong h.fit h.norm l) ?_ O
  exact returns_prod _ _ (fun _ hi => (ht.next h.fit hi).returns b L D h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Pass from an arbitrary native child record to the ticket at
the next paid section. A whole descendant forest is selected once. -/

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
local notation "Sum₀" => ∏ i ∈ (below), (base₀) i
local notation "Count₀" => ∏ i ∈ (below), (count₀) i

set_option maxHeartbeats 1100000 in
theorem pass (h : Setup g w F d) (hm : full) (c : cost₀)
    (ht : Target g w F t (.inr l)) (k : ℕ) (hk : k < n₀+1)
    (hy : Selects χ (lift J w (z₀) (old))
      (Bundle b (L₀) D F χ C a g (z₀) d s (16*K) (charge K δ)
        (ic) (below) (Sum₀)) (Count₀)) (a' : Bool) :
    Selects χ (task k a' (lift J w (z₀) (old)))
      ((ready) ((ic) (.inr l)) ((price₀)*a^(n₀+1)*(Sum₀))) (Count₀) := by
  have h₀ : Target g w F w (.inr l) := Or.inl rfl
  have hn := zero_lt_one.trans_le (c.rate.large.trans c.base)
  have hc : 0 ≤ (Count₀) :=
    prod_nonneg fun i _ => zero_le_one.trans (g.choices_one w F i)
  refine through hy hc (task k a') (fun y hy' => ?_)
  refine split c (h.portal hm ht) (h.portal hm h₀) (g.unit _) (ht.norm h.norm)
    (Nat.le_of_lt_succ hk) rfl (h.home (l := l)) (h.marking ht) (hm.on_grid w l)
    (prod_nonneg fun i _ => (Graph.debit_pos hn c.rate.positive i).le) ?_
    (fun _ hj => h.enclosed hj) hy' a'
  intro j hj
  have hs := Target.sight (t := z₀) (i := j)
    (show Target g w F (z₀) j from Or.inr ⟨l,rfl,child_inside hj⟩) h
  have hd : Sight g d F.ratio.val (z₀) ((ic) (.inr l)) :=
    (mul_le_mul_of_nonneg_right (by linarith only [h.deep] : d/2 ≤ d)
      (Graph.final_pos F.ratio_ge _).le).trans (h.original _)
  rw [← Pocket.home g w l]
  exact hs.within hd (h.fit.one.trans (band_ge h.fit)) h.large F.ratio_ge
    (g.unit _) (h.enclosed hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Merge a set of siblings in a specified chart and recover the
true debit of an unmarked branch. -/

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

theorem group (h : Setup g w F d) (c : cost₀)
    (ht : ∀ i ∈ (kids) o, Target g w F t i)
    (hs : ∀ i ∈ (kids) o, Selects χ (lift J w t (g.branch w b L D F i))
      ((ready) ((ic) i) ((base₀) i)) ((count₀) i)) :
    Selects χ (lift J w t (∏ i ∈ (kids) o, g.branch w b L D F i))
      (Bundle b (L₁) D F χ C a g t d s (16*K) (charge K δ)
        (ic) ((kids) o) (∏ i ∈ (kids) o, (base₀) i)) (∏ i ∈ (kids) o, (count₀) i) := by
  rw [map_prod]
  exact product h.fit c.rate (by linarith only [h.deep])
    (fun i => zero_le_one.trans (g.choices_one w F i)) hs
    (fun _ hi _ hj hn => Graph.distinct h.clear h.strong h.fit h.norm h.protect hi hj hn)
    (fun i hi j hj hn => h.apart (ht i hi) (ht j hj) hi hj hn)

theorem atom (h : Setup g w F d) (c : cost₀)
    (k : Diagram.Leg (σ)) (ht : Target g w F t (.inl k)) :
    Selects χ (lift J w t (g.branch w b L D F (.inl k)))
      ((ready) ((ic) (.inl k)) ((base₀) (.inl k))) ((count₀) (.inl k)) := by
  obtain ⟨m,hm,hh⟩ := c.legs _ (ht.norm h.norm)
  have he := children_biUnion (x := p) (one_lt_two.trans_le (Book.bound h.fit)) h.fit.ratio
    (mem_univ (.inl k))
  rw [no_child_leg (one_lt_two.trans_le (Book.bound h.fit)) h.fit.ratio,biUnion_empty] at he
  have hd : (base₀) (.inl k) = (price₀) := by
    unfold Graph.debit
    rw [← mul_prod_erase _ _ (mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩),← he,
      prod_empty,mul_one,show (Tree.item (p) (.inl k)).marks = 0 from rfl,pow_zero,mul_one]
  rw [hd]
  refine Selects.fixed (single b L D h m hm ?_ ?_ k ht) (g.choices_one w F _)
  · exact fun x => (mul_le_mul_of_nonneg_right (hh x) (zero_le_one.trans c.rate.large)).trans
      (le_max_left ..)
  linarith only [c.enough,F.period_gt]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
