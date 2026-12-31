module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Affine

/-! Spatially indexed response pieces of the observation grid determine the truncated reflected experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Reference
open Reference.Observation (Grid)
open Reference.Reflection (Region Split)
open Letter.Packet.Field.Plane (above mirrorTest)
open scoped Topology

/-- The same paired cells index the local readings and the source decomposition.
The chart embeds each compactly supported positive test on the open side. -/
structure Mesh (I X : Type) [Fintype I] [MetricSpace X] where
  count : ℕ → ℕ
  grid : ∀ n, Grid (count n) I
  a : ∀ n, Fin (count n) → I → ℝ
  small : ∀ n i, (grid n).size (a n i) ≤ 1/2
  layout : ∀ n, Layout (grid n) (a n)
  center : ∀ n, Fin (count n) → X
  radius : ℕ → ℝ
  pos : ∀ n, 0 < radius n
  width : Tendsto (fun n : ℕ => (n:ℝ)^2 * radius n + radius n) atTop (𝓝 0)
  half : Set X
  isOpen : IsOpen half
  side : ∀ n i, center n i ∈ half → i ∈ (layout n).side
  isometry : ∀ n i j, dist (center n ((layout n).pair i)) (center n ((layout n).pair j)) =
    dist (center n i) (center n j)
  chart : Point 2 → X
  continuous : Continuous chart
  positive : Set.MapsTo chart above half
  link : ∀ n, Fin (count n) → Fin (count n) → I → Field 2
  localize : ∀ n i j a (f : SpinTest 2), link n i j a f ≠ 0 →
    ∃ y ∈ tsupport ⇑f, dist (center n j) (chart y) ≤ radius n
  reflect : ∀ n i j a (f : Upper), link n i j a f.val =
    link n ((layout n).pair i) ((layout n).pair j) a (mirrorTest f.val)

namespace Mesh

variable {I X : Type} [Fintype I] [MetricSpace X] (d : Mesh I X)

def linear (n : ℕ) (i : Fin (d.count n)) (a : I) : Field 2 :=
  ∑ j, d.link n i j a

def trial (Q : FieldLaw 2) (n : ℕ) :=
  (d.grid n).tilt Q (d.a n) (d.linear n) (d.small n)

def split (h : Base Q) (n : ℕ) : Split (d.trial Q n) :=
  (d.layout n).split h (d.linear n) (d.small n)

def piece (n : ℕ) (i j : Fin (d.count n)) (x : (d.grid n).Box) : Field 2 :=
  (d.grid n).response (fun k => d.link n k j) i x

def cut (Q : FieldLaw 2) (n : ℕ) : Reflection.Cut (d.trial Q n) where
  piece := d.piece n
  continuous i j := continuous_finsetSum _ fun t _ =>
    ((d.grid n).continuous_cell i t).smul continuous_const
  full i x := by
    change (d.grid n).response (d.linear n) i x = ∑ j, d.piece n i j x
    simp only [Grid.response,linear,piece,Finset.smul_sum]
    rw [Finset.sum_comm]
  keep i j := dist (d.center n i) (d.center n j) ≤ (n:ℝ)^2 * d.radius n

def region (h : Base Q) : Region X (d.cut Q) (d.split h) where
  half := d.half
  isOpen := d.isOpen
  center := d.center
  radius := d.radius
  pos := d.pos
  width := d.width
  side := d.side
  cut _ _ _ := Iff.rfl
  pair n := (d.layout n).square
  flip n := (d.layout n).twice
  isometry := d.isometry

theorem supported (h : Base Q) (f : Upper) : (d.region h).Local f.val := by
  refine ⟨d.chart '' tsupport ⇑f.val,f.property.1.isCompact.image d.continuous,
    Set.image_subset_iff.mpr (fun _ hy => d.positive (f.property.2 hy)),?_⟩
  refine .of_forall fun n i j => ?_
  change Fin (d.count n) at i j
  refine ⟨fun x hx => ?_,fun hi x y he => ?_⟩
  · by_contra hn
    apply hx
    change (d.grid n).response (fun k => d.link n k j) i x f.val = 0
    rw [Grid.response_eval,Grid.apply]
    refine Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_
    by_contra ha
    obtain ⟨y,hy,hd⟩ := d.localize n i j a f.val ha
    exact hn ⟨d.chart y,⟨y,hy,rfl⟩,hd⟩
  · change d.piece n i j x f.val = d.piece n i j y f.val
    simp only [piece,Grid.response_eval,Grid.apply,he i hi]

theorem reflected (n : ℕ) (i j : Fin (d.count n)) (x : (d.grid n).Box) (f : Upper) :
    d.piece n i j ((d.layout n).flip x) f.val =
      d.piece n ((d.layout n).pair i) ((d.layout n).pair j) x (mirrorTest f.val) := by
  simp only [piece,Grid.response_eval,Grid.apply,Layout.flip,d.reflect n i j _ f]

end Mesh

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
