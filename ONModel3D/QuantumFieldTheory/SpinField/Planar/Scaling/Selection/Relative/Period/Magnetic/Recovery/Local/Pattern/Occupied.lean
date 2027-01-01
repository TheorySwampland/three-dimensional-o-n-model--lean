module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Cover


/-! Cancel a common dilation in the cost of an occupied site, including every subtraction in the physical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {w t : Family}

open Filter MeasureTheory
open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Return.Local.Response
open Placement (Layout place stack)
open Flow.Slot (Mass point)
open Word (Data Rule Simple Recognizes)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n k : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}
    {D : Data n} {q u v s : ℝ} {η : Wide} {a : Spacing}
    {P₀ : Probes n F q} {P₁ : Probes n F u} (p : Full.Chart η P₀ P)
    (p' : Full.Chart η P₁ P) (r : Rule F P H D)
    (hA : 1 ≤ F.protect) (hu : u < 1/2)

open Echo (raised Atom)
open Chamber (site)
open Initial.Place (compose)
open Flow.Slot (scale)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Current.Multiple (norm_le_radius)

variable {A : Type} {I : Finset Site} {i : Site}
    (B₀ : Chamber F u I i) (hqu : q ≤ u)
    (x : Fin I.card → Flow.Slot.Local F q)
    (Y : Fin I.card → Values n (Mass F u))

include r

theorem ball {w : Family} (hw : Mark.Interior w) (z : Point 2) (d : Spacing)
    (v : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ y in Metric.ball (d.val • z) (d.val*v), D.clipped (place 0 d w) t y) =
      ∫ y in Metric.ball z v, D.clipped w t y := by
  rw [← integral_indicator measurableSet_ball,UniqueCFT.Rigidity.Ward.integral_shift_scale _ 0 d.property,
    ← integral_smul,← integral_indicator measurableSet_ball]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have he : (0:Point 2) + d.val • y ∈ Metric.ball (d.val • z) (d.val*v) ↔
      y ∈ Metric.ball z v := by
    rw [zero_add,Metric.mem_ball,Metric.mem_ball,dist_eq_norm,dist_eq_norm,← smul_sub,
      norm_smul_of_nonneg d.property.le,mul_lt_mul_iff_right₀ d.property]
  dsimp only
  by_cases hy : y ∈ Metric.ball z v
  · rw [Set.indicator_of_mem (he.mpr hy),Set.indicator_of_mem hy]
    exact Word.clipped_place r hw 0 d ht y
  rw [Set.indicator_of_notMem (he.not.mpr hy),Set.indicator_of_notMem hy,smul_zero]

theorem dilation (hx : Simple x) (j : Fin I.card) (v : ℝ) {t : ℝ} (ht : 0 < t) :
    D.cost P (Flow.join Placement.empty ((B₀.layout hu).assemble (raised hqu x)).val)
      (x j).val.1 (Total.ball (B₀.layout hu) v j) t =
    D.cost P (points (I := I) x) (x j).val.1 (Metric.ball (site I j) v) t := by
  have hw := valid hu B₀ hqu x
  have he := r.low (0,B₀.zoom) _ _ hw (packed_valid hu B₀ hqu x)
    (Initial.Place.nodes _ _).symm
  rw [Full.empty_join,← from_points hu B₀ hqu x,Data.cost,Data.cost,
    Data.subtraction,Data.subtraction,← he]
  exact congrArg (· - _) (ball r (Mark.plain_interior r.fit hw.1 (plain x hx)) _ _ _ ht)

include p' hA in
theorem occupied (hx : ∀ j, Atom v P P₁ D (x j) (Y j)) :
    Tendsto (fun t => ∑ j, D.cost P (points (I := I) x)
      (x j).val.1 (Metric.ball (site I j) v) t) (𝓝[>] 0)
      (𝓝 (pair (P₁ Placement.empty) (∑ j, Echo.insert (η := η)
        (B₀.layout hu) hA hu (point η ∘ raised hqu x) Y j))) := by
  refine (Echo.balls p' r (B₀.layout hu) hA hu (Full.exterior_empty F u)
    (fun j => Fin.elim0 j) hqu x Y hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact Finset.sum_congr rfl fun j _ =>
    dilation r hu B₀ hqu x (fun i => (hx i).plain) j v ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern
end
