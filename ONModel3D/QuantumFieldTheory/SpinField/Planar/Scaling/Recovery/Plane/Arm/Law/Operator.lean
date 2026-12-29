module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Operator.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Assembly.Splice

/-! Full finite-layer diagonals omitting an open window commute
after compression with the physical algebra of that window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Law

open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane (Bit mem_block)
open Scaling.Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le localNet)
open UniqueCFT.Entropy
open Scaling.Equator.Contact.Outer (sites)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Recover (pullback)
open Light
open Scaling.Recovery.Plane.Arm.Exhaust (mem_aligned)

theorem Outside.mul {V : Ultrafilter Index} {a : ℕ → Spacing} {Y : Set ℂ}
    {f g : FunctionSpace} (h : Outside V a Y f) (h' : Outside V a Y g) :
    Outside V a Y (fun p w => f p w * g p w) := by
  filter_upwards [h,h'] with p hp hp' x y he
  exact congrArg₂ (· * ·) (hp x y he) (hp' x y he)

theorem row_commute (f : FunctionSpace) (p : Index) {s : Finset Bit}
    (hs : s ⊆ Patch.total p)
    (ho : ∀ x y : Words p, Wave.rest s x = Wave.rest s y → f p x = f p y)
    (T : Matrix (UniqueCFT.Entropy.Pattern s) (UniqueCFT.Entropy.Pattern s) ℂ) :
    Commute (row f p) (Wave.onRegion hs T) := by
  change row f p * Wave.onRegion hs T = Wave.onRegion hs T * row f p
  rw [row, Wave.onRegion, ← map_mul, ← map_mul]
  apply congrArg _
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, Matrix.one_apply]
  split_ifs with h
  · rw [ho x y h, mul_comm]
  · simp

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    {a : ℕ → Spacing} (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "P" => Light.Plane.realize hν v₀ ht
local notation "N" => localNet hν v₀ ht

set_option maxHeartbeats 800000 in
include he in
theorem remote {Y : Set ℂ} (hY : IsOpen Y) (hb : Bornology.IsBounded Y)
    (f : FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) (ho : Outside V a Y f) :
    pullback P (op V f hf) ∈ (N Y).commutant := by
  let Q := Rows.patch (sites t alignedPose Y)
  have hQ := Rows.patch_fit v₀ (sites t alignedPose Y)
  have hy : Sweep.Window Y := ⟨hY.measurableSet,hb⟩
  have hloc := Lower.Surface.ExteriorTest.localized («P» := Q)
    (Lower.Duality.exterior_actual hν hW ht) hY hy hQ
    (.of_forall fun _ => Finset.Subset.refl _)
  apply hloc (seq f hf)
  unfold Light.Recover.Remote
  filter_upwards [ho] with p hp hs X
  refine row_commute f p hs (fun x y hxy => hp x y ?_) X
  refine Hole.Assembly.agree.mpr fun k hk => Hole.Assembly.agree.mp hxy k ?_
  intro h
  exact hk ((mem_bits a Y p k.val).mpr
    ⟨hs h, (mem_aligned he hy p.1 k.val.1).mp (mem_block.mp h).1⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Law
