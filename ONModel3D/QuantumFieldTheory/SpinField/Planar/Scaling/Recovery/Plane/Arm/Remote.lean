module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Exterior.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Pullback

/-! True-angle readings that omit an open window commute with its full local algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal


open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open scoped Topology

open UniqueCFT.Entropy
open Scaling.Equator.Contact.Outer (sites)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Recover (pullback)
open Magnetic (op op_self)
open Hole (Reading)
open Light (Index Patch)
open Recovery.Plane.Contact (planePosition)
open Scaling.Recovery.Plane.Arm.Exhaust (mem_aligned)

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    {a : ℕ → Spacing} (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "P" => Light.Plane.realize hν v₀ ht
local notation "N" => localNet hν v₀ ht

include he in
theorem remote {Y : Set ℂ} (hY : IsOpen Y) (hb : Bornology.IsBounded Y)
    {b : ℕ → Reading}
    (hstay : ∀ᶠ i in U, ∀ k ∈ (b i).s, planePosition (a i) k.1 ∉ Y) :
    pullback P (op V b) ∈ (N Y).commutant := by
  let F (i : ℕ) := (b i).s.image Prod.fst
  let Q := Rows.patch (sites t alignedPose Y)
  have hQ := Rows.patch_fit v₀ (sites t alignedPose Y)
  have hy : Sweep.Window Y := ⟨hY.measurableSet,hb⟩
  have hloc := Lower.Surface.ExteriorTest.localized («P» := Q)
    (Lower.Duality.exterior_actual hν hW ht) hY hy hQ
    (.of_forall fun _ => Finset.Subset.refl _)
  apply hloc (Reading.multiplier b)
  have hF := Reading.multiplier_on b F v₀ fun i k hk => Finset.mem_image_of_mem _ hk
  unfold Light.Recover.Remote
  filter_upwards [hF,(Rows.first v₀).eventually hstay] with p hp hstay' hs X
  obtain ⟨hf,Z,hz⟩ := hp
  rw [hz]
  refine Light.Wave.disjoint_commute (Scaling.Equator.Plane.block_disjoint _ ?_) hf hs Z X
  refine Finset.disjoint_left.mpr ?_
  intro u hu hq
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hu
  exact hstay' k hk ((mem_aligned he hy p.1 _).mp hq)

theorem norm_le (b : ℕ → Reading) : ‖pullback P (op V b)‖ ≤ 1 :=
  (Lower.Far.pull_norm P _).trans (Reading.norm_operator_multiplier b V)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal
end
