module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Debit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Allowance
import Mathlib.Tactic.Linarith

/-! Only the two occurrences involved in a placement need a clear
view. This lets the enclosing chart be arbitrary away from its own
interior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open MeasureTheory Metric Set
open Atlas (area)
open Atlas.Gap (cover cover_measurable)
open QFTInfra.Foundation (radius)
variable {g : Graph} {z w : Atlas.Space} {K C B D R s r : ℝ}
    {U V : Set Atlas.Space}


variable {d : ℝ} {i j k : Fin g.word.1} {x : Item} {a : Atlas.Space}


def Sight (g : Graph) (d B : ℝ) (z : Atlas.Space) (i : Fin g.word.1) :=
  d/2 * g.finalScale B i ≤ dist (g.point i) (-z)

def two {g : Graph} (i j : Fin g.word.1) (u : Fin 2) := if u = (0 : Fin 2) then i else j

theorem Sight.pair (hi : Sight g d B z i) (hj : Sight g d B z j) :
    (g.select (two (g := g) i j)).Clearance (d/2) B z := by
  intro u
  change Sight g d B z (two (g := g) i j u)
  unfold two
  split
  · exact hi
  exact hj

theorem Sight.chart (hi : Sight g d B z i) (hd : 2 ≤ d)
    (hb : 1 ≤ B) (hz : ‖z‖ = 1) :
    Atlas.chart z ((g.place z).2 i).center = g.point i :=
  ((hi.pair hi).safe (by linarith only [hd]) hb).chart hb hz (0 : Fin 2)

theorem Sight.apart (hi : Sight g d B z i) (hj : Sight g d B z j)
    (ha : 1 ≤ K) (hd : 16*K ≤ d) (hb : 1 ≤ B) (hz : ‖z‖ = 1)
    (he : g.Separate d B i j) :
    Apart K B ((g.place z).2 i) ((g.place z).2 j) := by
  have h : (g.select (two (g := g) i j)).Separate d B (0 : Fin 2) (1 : Fin 2) := he
  exact h.place (hi.pair hj) hd ha hb hz

theorem Sight.within (hi : Sight g d B z i) (hj : Sight g d B z j)
    (ha : 1 ≤ K) (hd : 16*K ≤ d) (hb : 1 ≤ B) (hz : ‖z‖ = 1)
    (he : g.Enclosed d B i j) :
    Within K B ((g.place z).2 i) ((g.place z).2 j) := by
  have h : (g.select (two (g := g) i j)).Enclosed d B (0 : Fin 2) (1 : Fin 2) := he
  exact h.place (hi.pair hj) hd ha hb hz

theorem Sight.allows (hi : Sight g d B z i) (hg : g.Internal d B)
    (hd : 32 ≤ d) (hb : 1 ≤ B) : g.Allows B i z :=
  hg.allows (by linarith only [hd]) hb ((mul_lt_mul_of_pos_right
    (show 8 < d/2 by linarith only [hd]) (Graph.final_pos hb i)).trans_le hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! The current chart is the common readout chart or the pole of
an enclosing chain. The interior returns to that chart unchanged. -/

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

structure Setup (g : Graph) (w : Atlas.Space) (F : Frame κ) (d : ℝ) : Prop where
  fit : Fit F
  norm : ‖w‖ = 1
  clear : g.Clearance (d/2) F.ratio.val w
  original : g.Internal d F.ratio.val
  protect : g.Protected d F.ratio.val
  large : 16*band F ≤ d

def Target (g : Graph) (w : Atlas.Space) (F : Frame κ) (t : Atlas.Space)
    (i : Diagram.Branch (form (kinds (g.place w)))) :=
  t = w ∨ ∃ j, t = g.patch w j ∧
    Diagram.BranchInside F.protect F.ratio.val (Tree.data (g.place w)) i (.inr j)

omit [Fintype κ] in
theorem Setup.strong (h : Setup g w F d) : 16*F.protect ≤ d :=
  (Graph.span h.fit h.large).1

omit [Fintype κ] in
theorem Setup.deep (h : Setup g w F d) : 32 ≤ d := by
  linarith only [h.strong,h.fit.protect]

omit [Fintype κ] in
theorem Setup.legal (h : Setup g w F d) : Legal F.protect F.ratio.val (g.place w).2 :=
  h.protect.legal h.clear h.strong h.fit.one F.ratio_ge h.norm

omit [Fintype κ] in
theorem Target.next (ht : Target g w F t j) (h : Fit F) (hi : i ∈ kids (some j)) :
    Target g w F t i := by
  rcases ht with he|⟨k,rfl,hk⟩
  · exact Or.inl he
  exact Or.inr ⟨k,rfl,(child_inside hi).trans (one_lt_two.trans_le (Book.bound h)) h.ratio hk⟩

omit [Fintype κ] in
theorem Target.norm (ht : Target g w F t i) (hw : ‖w‖ = 1) : ‖t‖ = 1 := by
  rcases ht with he|⟨k,rfl,_⟩
  · rwa [he]
  exact g.unit _

omit [Fintype κ] in
theorem Target.sight (ht : Target g w F t i) (h : Setup g w F d) :
    Sight g d F.ratio.val t (g.index w i) := by
  rcases ht with he|⟨k,rfl,hk⟩
  · rw [he]
    exact h.clear _
  obtain ⟨a,rfl⟩ := g.found w F k i (Interior.mem.mpr hk)
  exact Graph.inside_clear h.clear h.original h.strong h.fit h.norm k a

theorem Target.returns (ht : Target g w F t i) (h : Setup g w F d) :
    Mixed.returns w t (g.branch w b L D F i) := by
  rcases ht with he|⟨k,rfl,hk⟩
  · rw [he,Mixed.returns,diagonal,diagonal]
  exact Graph.reverse b L D h.clear h.original h.strong h.fit h.norm i hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Recover the portal for every eligible target, using only the
original index. Native radii and units are independent of the chart
in which the exterior is read. -/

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

open QFTInfra.Foundation (radius)

structure Domain (g : Graph) (F : Frame κ) (d K s : ℝ) : Prop where
  bounded : ∀ i, (g.word.2 i).marks ≠ 0 → radius (g.word.2 i).center ≤ 2
  grid : ∀ i, (g.word.2 i).marks ≠ 0 → OnGrid F (g.word.2 i).seat
  small : ∀ i, (g.word.2 i).marks ≠ 0 → d*g.finalScale F.ratio.val i ≤ 1
  scale : ∀ i, (g.word.2 i).marks ≠ 0 → K*(36*F.period*g.finalScale F.ratio.val i) ≤ s

omit [Fintype κ]

theorem Setup.enclosed (h : Setup g w F d) (hi : i ∈ kids (some j)) :
    g.Enclosed d F.ratio.val (g.index w i) (g.index w j) := by
  have ht := (Tree.item_within _ _).mpr (child_inside hi)
  rw [Graph.placed,Graph.placed] at ht
  exact (h.protect.within h.clear h.strong h.fit.one F.ratio_ge h.norm).mp ht

theorem Setup.apart (h : Setup g w F d)
    (ht : Target g w F t i) (ht' : Target g w F t j)
    (hi : i ∈ kids o) (hj : j ∈ kids o) (hn : i ≠ j) :
    Apart (band F) F.ratio.val ((g.place t).2 (g.index w i)) ((g.place t).2 (g.index w j)) :=
  (ht.sight h).apart (ht'.sight h) (h.fit.one.trans (band_ge h.fit)) h.large
    F.ratio_ge (ht.norm h.norm)
    (Graph.distinct h.clear h.strong h.fit h.norm h.protect hi hj hn)

theorem marked (g : Graph) (w : Atlas.Space) (l : Diagram.Chain (form (kinds (g.place w)))) :
    (g.word.2 (g.index w (.inr l))).marks ≠ 0 := by
  rw [← g.native]
  exact Nat.succ_ne_zero _

theorem Domain.on_grid (hm : Domain g F d K s) (w : Atlas.Space)
    (l : Diagram.Chain (form (kinds (g.place w)))) : OnGrid F ((g.initial w).2 l) := by
  have hh := hm.grid _ (marked g w l)
  rw [← g.native] at hh
  exact hh

theorem Setup.portal (h : Setup g w F d)
    (hm : Domain g F d K s) (ht : Target g w F t (.inr l)) :
    Portal F g (g.patch w l) t ((g.initial w).2 l) ((σ).2.2 l)
      (g.index w (.inr l)) d K s := by
  have hl := marked g w l
  have hh := hm.bounded _ hl
  rw [← g.native] at hh
  refine ⟨?_,?_,?_,h.original (g.index w (.inr l)),ht.sight h,?_,hh,hm.small _ hl,hm.scale _ hl⟩
  · rw [Graph.point,← g.native]
    rfl
  · rw [Graph.initialScale,← g.native]
    exact mul_le_of_le_one_left ((g.initial w).2 l).2.property.le (Atlas.unit_le _)
  · rw [Graph.finalScale,← g.native]
    rfl
  have hb := h.large
  unfold band at hb
  linarith only [hb,mul_le_mul_of_nonneg_right h.fit.protect F.period_pos.le,F.period_pos]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
