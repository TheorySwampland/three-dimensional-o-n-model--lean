module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond.Exhaust

/-! Locality in the ambient net gives a finite logarithmic moment on
the smaller real graph and fixes all the subspaces in the exhaustion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle

open MeasureTheory Critical Margin Filter QFTInfra.Foundation Set
open Critical.Rotation (EnergyPoint)
open Transfer (diamond past diamond_open)
open UniqueCFT.Modular.Inclusion (Ground)
open Vacuum (network)

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Measure EnergyPoint} {a b : ℝ} {D : Set (Point 2)}

theorem finite_of_map {K : ClosedSubmodule ℝ H} {L : ClosedSubmodule ℝ E}
    {V : H →ₗᵢ[ℂ] E} (hmap : ∀ y ∈ K, V y ∈ L)
    {x : H} (hx : x ∈ K) (hw : FiniteForm L (V x)) : FiniteForm K x := by
  have hc : ContinuousOn (resolvent K x) (Ioi 0) := by
    apply (Projection.Axis.continuousOn_value K x).sub
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun _ hs => (add_pos one_pos (mem_Ioi.mp hs)).ne')
  refine hw.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (resolvent_nonneg hx ht)]
  exact resolvent_mono hmap x ht

theorem exhausts {u : ℕ → ℝ} (hm : Monotone u) (ha : Tendsto u atTop atTop) (b : ℝ) :
    Projection.Axis.Exhausts (fun n => realWindows σ (diamond (u n) b)) (realWindows σ (past b)) :=
  realWindows_exhausts ((Transfer.diamond_mono b).comp hm)
    (fun _ => diamond_open _ _) (Transfer.diamond_iUnion ha b)

variable [CompleteSpace E] {G : Ground E} {V : Lp ℂ 2 σ →ₗᵢ[ℂ] E}

theorem maps (hV : Crossing.InNet G V) (ho : IsOpen D) :
    ∀ x ∈ realWindows σ D, V x ∈ network G (wedgeCoordinates '' D) := by
  have he := realWindows_inNet hV (show IsOpen (wedgeCoordinates '' D) from wedgeCoordinates.toHomeomorph.isOpenMap D ho)
  rw [preimage_image_eq _ wedgeCoordinates.injective] at he
  exact he

theorem standard (hV : Crossing.InNet G V) (ho : IsOpen D)
    (hd : Dense (Submodule.span ℂ (Projection.windows (spectralLeg σ) D) : Set (Lp ℂ 2 σ)))
    (hs : Standard (network G (wedgeCoordinates '' D))) :
    Standard (realWindows σ D) := by
  have he := realWindows_standard_of_dense hV
    (show IsOpen (wedgeCoordinates '' D) from wedgeCoordinates.toHomeomorph.isOpenMap D ho) hs
  rw [preimage_image_eq _ wedgeCoordinates.injective] at he
  exact he hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle
