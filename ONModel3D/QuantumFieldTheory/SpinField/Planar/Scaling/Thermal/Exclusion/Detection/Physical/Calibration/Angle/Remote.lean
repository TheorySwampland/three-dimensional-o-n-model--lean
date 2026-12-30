module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Commutant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Algebra

/-! Fixed-digit matrices on disjoint sites commute. Weak convergence
of truncations carries that relation to every bounded exterior row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row hit)
open Stiffness.Markov (level upper lower mirror reindex)
open Planar.Recovery.Plane.Sheet.Mirror (Gate)
open Thermal.Exclusion.Detection.Positive (square)
open Positive.Rank (bottom coord)
open scoped InnerProductSpace

variable {h : ℕ} {s t : Finset Bit} {x y : Row s}

open Equator.Loop.Time.Light
open Positive.Rank (Patch)
open Positive.Disk (Exterior extension attach intertwines)
open Positive.Cross.Plane (State)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (hh : 1 ≤ h)

open Equator.Plane (block)

private theorem disjoint_digit (hd : Disjoint s t) (M : Matrix (Row s) (Row s) ℂ)
    (N : Matrix (Row t) (Row t) ℂ) : Commute (Edge.digit hν s M) (Edge.digit hν t N) := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Row (s ∪ t))
  have hs : s ⊆ s ∪ t := Finset.subset_union_left
  have ht : t ⊆ s ∪ t := Finset.subset_union_right
  have hc := (Wave.disjoint_commute hd hs ht M N).map e.symm
  rw [← Edge.digit_extend hν hs,← Edge.digit_extend hν ht]
  change _ * _ = _ * _
  rw [← Edge.digit_mul,← Edge.digit_mul,hc.eq]

variable {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {i : ℕ} {X : Ultra.operators Wave.Layer} {B : Finset UniqueCFT.Entropy.Sweep.Site}

include hW in
theorem remote (hX : Plane.rowOn W X i B)
    (hd : ∀ v ∈ B, exchange (place v) ∉ square h) :
    Positive.Disk.Split.Outside hh (reduction hν W X i) := by
  obtain ⟨K,hK⟩ := X.property
  obtain ⟨T,hT,ht⟩ := Edge.truncations hν hW hX hK
  have hm := Edge.truncated_weak hν hW hK ht (fun d => Edge.Fixed.bound hν (hT d))
  refine outside_of_commute hν hh fun s hs x y => ?_
  let A := piece hν x y
  have hc (d : ℕ) : Commute (T d) A := by
    obtain ⟨m,M,_,he⟩ := hT d
    rw [← he]
    refine disjoint_digit hν (s := block m B) (t := s) ?_ _ _
    refine Finset.disjoint_left.mpr fun v hv hw => ?_
    exact hd _ (Finset.mem_product.mp hv).1 (hs _ (Equator.Plane.Bridge.in_area ⟨v,hw⟩))
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  change ⟪w,Edge.rowWeak ν W i X (A v)⟫_ℂ = ⟪w,A (Edge.rowWeak ν W i X v)⟫_ℂ
  rw [← adjoint_inner_left A]
  refine tendsto_nhds_unique (hm w (A v)) ((hm (adjoint A w) v).congr fun d => ?_)
  rw [adjoint_inner_left]
  exact congrArg (inner ℂ w) (DFunLike.congr_fun (hc d).eq.symm v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle
end
