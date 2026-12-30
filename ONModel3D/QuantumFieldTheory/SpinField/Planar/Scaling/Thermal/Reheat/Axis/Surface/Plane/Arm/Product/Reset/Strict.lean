module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Strict.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Strict.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Gram.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Embed.Codes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Action.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection.Common
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Strict

/-! The limiting share is strictly positive. Any zero set would give a reading
annihilating the vacuum and therefore vanishing in the field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery.Plane
open Hole (Reading)
open scoped Topology
open Equator.Loop.Time.Light
open Light.Plane (nested nested_le)
open Collar (Reads)
open Limit (balance balance_bound)
open Planar.Recovery.Plane.Arm.Diagonal (op_commute)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Planar.Recovery.Plane.Arm.Product.Reset (op_zero swap)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2} {β : ℕ → Length.Band}
    {S : LatticeFamily} {z a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Surface.Realization ρ β μ π G (fun i => Planar.Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {J : space μ →ₗᵢ[ℂ] Hilbert β (nested_le U hW) (ht.mono_left hu)}
    (l : Link ρ β μ π G (nested_le U hW) (ht.mono_left hu) J)
    (hi : Opening.Expands r) (hcorner : Guard.Corner) (hscr : Opening.Buffer.Screens)

set_option maxHeartbeats 900000 in
include hS hβ he l hi hcorner hscr in
/-- The nonnegative limit of the thermal share of a far side is strictly positive. -/
theorem strict
    {X Y Q : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXY : Disjoint X Y) (hXQ : Disjoint (closure X) (closure Q))
    (hZ : Bornology.IsBounded (X ∪ Q) ∨ Bornology.IsBounded (X ∪ Q)ᶜ)
    (hrX : Opening.Regular ρ β μ π G a X) (hrY : Opening.Regular ρ β μ π G a Y)
    (hrQ : Opening.Regular ρ β μ π G a (X ∪ Q))
    (ho : Law.Outside (nested U W) a Y (balance β a X Y Q))
    {s : ℕ → Reading} {σ : Field 2 → ℝ} (hs : Reads ρ π G a U Y s σ) (h₀ : ∀ φ, 0 ≤ σ φ)
    (h : Law.op (nested U W) (balance β a X Y Q) (balance_bound β a X Y Q) (Ultra.vector (nested U W) (Surface.state β)) =
      Magnetic.op (nested U W) s (Ultra.vector (nested U W) (Surface.state β))) :
    ∀ᵐ φ ∂μ.toMeasure, 0 < σ φ := by
  let V := nested U W
  have hv : (V : Filter Index) ≤ mesh U := nested_le U hW
  have hd' : Disjoint X Q := hXQ.mono subset_closure subset_closure
  have hm : MemLp σ 2 μ.toMeasure :=
    MemLp.of_bound (hs.2.1.mono zeroRecord_le le_rfl).aestronglyMeasurable 1
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (hs.2.2.1 φ))
  have hJ := Action.strong_record r hu hrY hm s hs.1 hs.2.2.2
  let E : Set (Field 2) := {φ | hJ.mk σ φ = 0}
  have hE : MeasurableSet[Footprint.J μ (closure Y)ᶜ] E :=
    hJ.stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
  obtain ⟨b, f, hb, hf⟩ := Collar.exists_reads r hS hβ hu hrY
    (F := E.indicator fun _ => 1) (measurable_const.indicator hE)
    fun φ => by by_cases hφ : φ ∈ E <;> simp [hφ]
  let ω := Ultra.vector V (Surface.state β)
  let R := Ultra.vector V (Law.root β a X Y hXY)
  let R' := Ultra.vector V (Law.root β a X Q hd')
  let T := Law.op V (balance β a X Y Q) (balance_bound β a X Y Q)
  let T' := Law.op V (balance β a X Q Y) (balance_bound β a X Q Y)
  let B := Magnetic.op V b
  let bs (i : ℕ) := Magnetic.multiply (b i) (s i)
  have hbs : Reads ρ π G a U Y bs fun φ => f φ * σ φ := Collar.Reads.multiply r.mesh r.field hb hs
  have hbs₀ : Magnetic.op V bs ω = 0 := by
    refine (reads_zero l hbs).mpr ?_
    filter_upwards [hf, hJ.ae_eq_mk] with φ h₁ h₂
    rw [h₁, h₂]
    by_cases hφ : φ ∈ E
    · rw [show hJ.mk σ φ = 0 from hφ, mul_zero]
      rfl
    · rw [Set.indicator_of_notMem hφ, zero_mul]
      rfl
  have hBTω : B (T ω) = 0 := by
    rw [show T ω = Magnetic.op V s ω from h, ← mul_apply_eq_comp, ← Magnetic.op_multiply]
    exact hbs₀
  have hbsR : Magnetic.op V bs R = 0 := by
    have hz := root_of_state β V a hXY (fun p => (bs p.1).wave p) (fun _ _ => 0)
      (fun p => (bs p.1).abs_wave_le_one p) (fun _ _ => by simp) (reading_outside hv hbs.1)
      (.of_forall fun _ _ _ _ => rfl) (by rw [op_reading, op_zero, zero_apply]; exact hbs₀)
    rwa [op_reading, op_zero, zero_apply] at hz
  have hTR : T R = Magnetic.op V s R := by
    have hz := root_of_state β V a hXY _ (fun p => (s p.1).wave p) (balance_bound β a X Y Q)
      (fun p => (s p.1).abs_wave_le_one p) ho (reading_outside hv hs.1) h
    rwa [op_reading] at hz
  have hgen : B (T' R') = 0 := by
    rw [show T' R' = T R from Limit.balance_root β a X Q Y V hd' hXY, hTR, ← mul_apply_eq_comp,
      ← Magnetic.op_multiply]
    exact hbsR
  let K := (B * T').toLinearMap.ker
  have hK : IsClosed (K : Set (Intersection.H V)) := (B * T').isClosed_ker
  have hmem : ω ∈ K := by
    have hvac := Collar.vacuum_mem r hS hβ hu hW ht he hi hcorner hscr hoX hbX hXQ hd' hZ hrX hrQ
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hK hvac
    rintro _ ⟨_, ⟨u, _, rfl⟩, _, ⟨_, ⟨v, _, rfl⟩, _, rfl, rfl⟩, rfl⟩
    change B (T' (Magnetic.op V u (Magnetic.op V v R'))) = 0
    rw [swap (Law.op_read V _ (balance_bound β a X Q Y) u), swap (Law.op_read V _ (balance_bound β a X Q Y) v),
      swap (op_commute V b u), swap (op_commute V b v), hgen, map_zero, map_zero]
  have hB : B ω = 0 := by
    have hsum : T ω + T' ω = ω := Limit.balance_state β a X Y Q V
    rw [← hsum, map_add, hBTω, zero_add]
    exact hmem
  have hzero := (reads_zero l hb).mp hB
  filter_upwards [hzero, hf, hJ.ae_eq_mk] with φ h₁ h₂ h₃
  refine (h₀ φ).lt_of_ne fun hne => ?_
  have hφ : φ ∈ E := (h₃.symm.trans hne.symm : hJ.mk σ φ = 0)
  rw [h₂, Set.indicator_of_mem hφ] at h₁
  exact one_ne_zero h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset
end
