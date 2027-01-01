module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Protection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Scalar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Localize the one physical gap integral by a measurable region.
Charges for disjoint regions may be summed before integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open MeasureTheory Metric
open Atlas (area)
open Atlas.Gap (cover cover_mono cover_measurable)
open Set (Ioc)
variable {T : Type} {g : Graph} {U V : Set Atlas.Space}
    {d s r B : ℝ} {i j : Fin g.word.1}

def slice (g : Graph) (U : Set Atlas.Space) (r : ℝ) :=
  area.real (U ∩ cover g.point g.initialScale r) / r^4

def part (g : Graph) (s : ℝ) (U : Set Atlas.Space) :=
  ∫ r in Ioc 0 s, slice g U r

theorem slice_le (g : Graph) (U : Set Atlas.Space) (r : ℝ) :
    slice g U r ≤ Atlas.Gap.density g.point g.initialScale r :=
  div_le_div_of_nonneg_right (measureReal_mono Set.inter_subset_right) (by positivity)

theorem positive (g : Graph) (U : Set Atlas.Space) (r : ℝ) : 0 ≤ slice g U r :=
  div_nonneg measureReal_nonneg (by positivity)

theorem integrable (g : Graph) (U : Set Atlas.Space) (s : ℝ) :
    IntegrableOn (slice g U) (Ioc 0 s) := by
  have hm : Monotone (fun r => area.real (U ∩ cover g.point g.initialScale r)) :=
    fun _ _ h => measureReal_mono (Set.inter_subset_inter_right _ (cover_mono _ _ h))
  exact (Atlas.Gap.integrable g.initial_pos g.point s).mono'
    (hm.measurable.div (measurable_id.pow_const 4)).aestronglyMeasurable
    (.of_forall fun r => (Real.norm_of_nonneg (positive g U r)).trans_le (slice_le ..))

theorem part_nonneg (g : Graph) (U : Set Atlas.Space) (s : ℝ) : 0 ≤ part g s U :=
  integral_nonneg (positive g U)

theorem part_univ (g : Graph) (s : ℝ) : part g s Set.univ = g.gap s := by
  simp only [part,slice,Set.univ_inter,Graph.gap,Atlas.Gap.total,Atlas.Gap.density,Atlas.Gap.mass]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! The physical reserve sums over siblings and is inherited by an
enclosing chain. The same integral is used at every depth. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open MeasureTheory Metric
open Atlas (area)
open Atlas.Gap (cover cover_mono cover_measurable)
open Set (Ioc)
variable {T : Type} {g : Graph} {U V : Set Atlas.Space}
    {d s r B : ℝ} {i j : Fin g.word.1}

theorem part_sum (g : Graph) (s : ℝ) (I : Finset T) (f : T → Set Atlas.Space)
    (hm : ∀ i ∈ I, MeasurableSet (f i)) (hd : (I : Set T).PairwiseDisjoint f)
    (hu : ∀ i ∈ I, f i ⊆ U) :
    ∑ i ∈ I, part g s (f i) ≤ part g s U := by
  unfold part
  rw [← integral_finsetSum _ (fun i _ => integrable g (f i) s)]
  refine integral_mono (integrable_finsetSum _ (fun _ _ => integrable ..))
    (integrable g U s) fun r => ?_
  unfold slice
  let S := cover g.point g.initialScale r
  let V := fun i => f i ∩ S
  have ht : (I : Set T).PairwiseDisjoint V := by
    intro i hi j hj hne
    exact (hd hi hj hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [← sum_div,← measureReal_biUnion_finset ht
    (fun i hi => (hm i hi).inter (cover_measurable ..))]
  refine div_le_div_of_nonneg_right (measureReal_mono ?_) (by positivity)
  exact Set.iUnion₂_subset fun i hi _ h => ⟨hu i hi h.1,h.2⟩

def region (g : Graph) (d B : ℝ) (i : Fin g.word.1) := ball (g.point i) (d*g.finalScale B i)

theorem separate (h : g.Separate d B i j) :
    Disjoint (region g d B i) (region g d B j) := by
  refine Set.disjoint_left.mpr fun z hi hj => ?_
  have he := dist_triangle (g.point i) z (g.point j)
  rw [dist_comm (g.point i) z] at he
  unfold Graph.Separate at h
  exact h.not_ge (he.trans (add_le_add (mem_ball.mp hi).le (mem_ball.mp hj).le))

theorem inside (h : g.Enclosed d B i j) (hd : 1 ≤ d) (hb : 1 ≤ B) :
    region g d B i ⊆ region g d B j := by
  intro x hx
  have hj := (Graph.hole_le (g := g) hd hb j).trans
    (le_mul_of_one_le_left (Graph.final_pos hb j).le hd)
  exact mem_ball.mpr ((dist_triangle x (g.point i) (g.point j)).trans_lt
    ((add_lt_add_left (mem_ball.mp hx) _).trans_le ((add_comm _ _).trans_le (h.le.trans hj))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! The disjoint physical reserve may be spent once in all terminal
branches, including at an arbitrary stopping set of cuts. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word Network

namespace Graph

variable {κ : Type}
    (g : Graph) (w : Atlas.Space) (F : Frame κ)
local notation "σ" => form (kinds (g.place w))
local notation "p" => Tree.data (g.place w)

open Mixed.Terminal Metric
open Diagram.Forest (children children_incomparable child_inside)
variable {g w F} {d s : ℝ}
    (hc : g.Clearance (d/2) F.ratio.val w)
    (hd : 16*F.protect ≤ d) (h : Fit F) (hw : ‖w‖ = 1)
    (hp : g.Protected d F.ratio.val)

def fund (g : Graph) (w : Atlas.Space) (F : Frame κ) (d s : ℝ)
    (i : Diagram.Branch (form (kinds (g.place w)))) :=
  part g s (region g d F.ratio.val (g.index w i))

include hc hd h hw hp

theorem distinct {z : Option (Diagram.Branch (σ))} {i j : Diagram.Branch (σ)}
    (hi : i ∈ children F.protect F.ratio.val (p) univ z)
    (hj : j ∈ children F.protect F.ratio.val (p) univ z) (hne : i ≠ j) :
    g.Separate d F.ratio.val (g.index w i) (g.index w j) := by
  have hl := hp.legal hc hd h.one F.ratio_ge hw
  have ho (i j : Diagram.Branch (σ)) (hi : i ∈ children F.protect F.ratio.val (p) univ z)
      (hj : j ∈ children F.protect F.ratio.val (p) univ z)
      (he : g.Enclosed d F.ratio.val (g.index w i) (g.index w j)) : False := by
    have hh := he.place hc hd h.one F.ratio_ge hw
    rw [← placed,← placed] at hh
    exact children_incomparable hi hj ((Tree.item_within _ _).mp hh)
  exact (hp ((g.indexing w F h hl).ne hne)).resolve_right
    (fun he => he.elim (ho i j hi hj) (ho j i hj hi))

theorem children_fund (s : ℝ) (j : Diagram.Chain (σ)) :
    ∑ i ∈ g.below w F j, g.fund w F d s i ≤ g.fund w F d s (.inr j) := by
  refine part_sum g s _ (fun i => region g d F.ratio.val (g.index w i)) (fun _ _ => measurableSet_ball)
    (fun _ hi _ hj hn => separate (distinct hc hd h hw hp hi hj hn)) ?_
  intro i hi
  have hu := (Tree.item_within _ _).mpr (child_inside hi)
  rw [placed,placed] at hu
  exact Terminal.inside ((hp.within hc hd h.one F.ratio_ge hw).mp hu)
    (by linarith only [hd,h.one]) F.ratio_ge

theorem roots_fund (s : ℝ) :
    ∑ i ∈ g.rootsAt w F, g.fund w F d s i ≤ g.gap s := by
  rw [← part_univ]
  exact part_sum g s _ (fun i => region g d F.ratio.val (g.index w i)) (fun _ _ => measurableSet_ball)
    (fun _ hi _ hj hn => separate (distinct hc hd h hw hp hi hj hn))
    (fun _ _ => Set.subset_univ _)

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
