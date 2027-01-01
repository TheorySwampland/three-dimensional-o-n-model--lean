module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Batch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Fore
import Mathlib.Tactic.Linarith

/-! Allocate one magnetic leg to its original occurrence. The new
radius is a period value, with no previous area charge. -/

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

theorem single (h : Setup g w F d)
    (m : Leg → J) (hm : Changes (induced L t w) (snap F 1) m)
    (hh : ∀ x, ‖χ (m x)‖ * C ≤ H)
    (hk : F.period ≤ K)
    (k : Diagram.Leg (σ)) (ht : Target g w F t (.inl k)) :
    Record b (induced L t w) D F χ C a g t d s K η (g.index w (.inl k)) H
      (lift J w t (g.branch w b L D F (.inl k))) := by
  let j := g.index w (.inl k)
  let x := leg w t ((p).1 k)
  have he : (g.place t).2 j = .inl x := by
    have hp : (g.word.2 j).center ∈ Atlas.openDomain (g.pole j) w :=
      h.clear.allows h.original h.deep F.ratio_ge j _
        (by rw [sub_self,Mobius.Table.radius_zero]; exact
          mul_nonneg (by norm_num) ((g.word.2 j).last_pos F.ratio_ge).le)
    have hx : (g.place w).2 j = .inl ((p).1 k) := (g.placed w _).symm
    have hv := congrArg (fun i : Item => i.pin) hx
    change (item (g.pole j) w (g.word.2 j)).pin = _ at hv
    have hn := g.native w (.inl k)
    change (Sum.inl ((g.initial w).1 k) : Item) = g.word.2 j at hn
    change item (g.pole j) t (g.word.2 j) = _
    rw [← hn] at hp hv ⊢
    change leg _ _ _ = (p).1 k at hv
    unfold x
    rw [← hv,transfer_leg (g.unit j) h.norm hp]
    rfl
  rw [Graph.branch_leg _ _ _ _ _ _ h.fit,lift_token]
  refine ⟨⊥,⟨valid_bot,fun _ => Set.empty_subset _,fun _ _ hf => False.elim hf⟩,?_⟩
  rw [paid_bot,mul_zero,Real.exp_zero,mul_one]
  refine hm.token h.fit hk x (hh x) (v := g.place t) ⟨j,he⟩ ?_
  intro hx
  have hp := (ht.sight h).chart (by linarith only [h.deep]) F.ratio_ge (ht.norm h.norm)
  have hu := g.place_initial t j
  rw [he] at hu
  change Atlas.chart t ((g.place t).2 j).center = _ at hp
  rw [he] at hp
  refine ⟨?_,j,(dist_self _).trans_le (Graph.final_pos F.ratio_ge _).le,?_,?_,
    fun _ _ => Set.disjoint_empty _⟩
  · change At F K (g.place t) ((g.place t).2 j) _
    rwa [he]
  · have h₁ := (snap_range F zero_lt_one x).2
    rw [one_mul] at h₁
    rw [← hu]
    exact (mul_le_of_le_one_left x.2.1.property.le (Atlas.unit_le _)).trans
      (h₁.trans (mul_le_mul_of_nonneg_right hk (snap F 1 x).property.le))
  change dist (Atlas.chart t x.1) (g.point j) + (snap F 1 x).val ≤ _
  change Atlas.chart t x.1 = _ at hp
  rw [hp,dist_self,zero_add]
  exact le_mul_of_one_le_left (snap F 1 x).property.le (F.period_gt.le.trans hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Carry uncut child records into their parent position, without
changing the previous charge. -/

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

variable {T : Section} {x : Space J} {r : ℝ}
local notation "At₀" => induced L t w
local notation "Index" => g.index w
local notation "Q" => ((p).2 l)
local notation "R" => move (g.patch w l) t (Prod.snd (g.initial w) l)
local notation "below" => g.below w F l

omit [Fintype κ]

theorem Setup.step (h : Setup g w F d) (ht : Target g w F t j)
    (hi : i ∈ kids (some j)) :
    Within (band F) F.ratio.val ((g.place t).2 ((Index) i)) ((g.place t).2 ((Index) j)) :=
  ((ht.next h.fit hi).sight h).within (ht.sight h) (h.fit.one.trans (band_ge h.fit))
    h.large F.ratio_ge (ht.norm h.norm) (h.enclosed hi)

theorem moved (g : Graph) (w t : Atlas.Space) (l : Diagram.Chain (form (kinds (g.place w)))) :
    (g.place t).2 ((g.index w) (.inr l)) = .inr ((move (g.patch w l) t (Prod.snd (g.initial w) l)).1,(move (g.patch w l) t (Prod.snd (g.initial w) l)).2,(form (kinds (g.place w))).2.2 l) := by
  change item _ _ _ = _
  rw [← Graph.native]
  rfl

theorem home (g : Graph) (w : Atlas.Space) (l : Diagram.Chain (form (kinds (g.place w)))) :
    (g.place (g.patch w l)).2 ((g.index w) (.inr l)) =
      .inr ((Prod.snd (g.initial w) l).1,(Prod.snd (g.initial w) l).2,(form (kinds (g.place w))).2.2 l) := by
  rw [moved,move_diagonal]

theorem Setup.marking (h : Setup g w F d) (ht : Target g w F t (.inr l)) :
    Marking F g t ((Index) (.inr l)) (R) ((σ).2.2 l) :=
  Marking.of_site (by linarith only [h.deep]) (ht.norm h.norm) (ht.sight h) (moved ..)

theorem Setup.high (h : Setup g w F d)
    (ha : Batch g d F.ratio.val (Index) (below) T)
    (r : ℝ) (v : Atlas.Space) (hv : v ∈ T r) :
    r ≤ g.initialScale ((Index) (.inr l))/2 := by
  obtain ⟨j,hj,hj'⟩ := ha.inside _ _ hv
  exact (hj'.parent (by linarith only [h.deep]) F.ratio_ge (h.enclosed hj)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! On the uncut alternative the larger rounded sphere receives all
previously paid sections intact. -/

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

variable {T : Section} {x : Space J} {r : ℝ}
local notation "At₀" => induced L t w
local notation "Index" => g.index w
local notation "Q" => ((p).2 l)
local notation "R" => move (g.patch w l) t (Prod.snd (g.initial w) l)
local notation "below" => g.below w F l

set_option maxHeartbeats 850000 in
theorem uncut (h : Setup g w F d) (ht : Target g w F t (.inr l))
    (hc : Rate χ C a) (hk : F.period ≤ K) (hh : C ≤ H) (hr : 0 ≤ r)
    (hx : Bundle b (At₀) D F χ C a g t d s K η (Index) (below) r x) :
    Record b (At₀) D F χ C a g t d s K η ((Index) (.inr l))
      (H*a^((σ).2.2 l+1)*r)
      (packet b (At₀) D F.ratio (pitch F (R)) ((σ).2.2 l+1) x) := by
  obtain ⟨T,ha,hx'⟩ := hx
  have hd : 4 ≤ d := by linarith only [h.deep]
  have hm := h.marking ht
  rw [packet_apply]
  refine ⟨T,ha.outer hd F.ratio_ge (fun _ hj => h.enclosed hj),?_⟩
  have h' : C*a^((σ).2.2 l+1)*r ≤ H*a^((σ).2.2 l+1)*r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (pow_pos hc.positive _).le) hr
  refine Ticket.mono (U := Keeps g t F K ((Index) (.inr l)) T) ?_
    (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le) (fun _ => id)
  rw [mul_assoc (C*_)]
  refine hx'.packet h.fit hc (pitch_grid F (R)) _ ?_
    (hm.uncut h.fit hk (h.high ha)) ?_
  · rintro u ⟨j,hj,hu⟩
    have he := h.step ht hj
    rw [hm.site] at he
    exact hu.1.1.fits h.fit he
  rintro u ⟨j,hj,hu⟩
  refine ⟨⟨?_,hu.1.2⟩,hu.2.parent hd F.ratio_ge (h.enclosed hj)⟩
  have he := h.step ht hj
  rw [hm.site] at he ⊢
  exact hu.1.1.parent h.fit he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
