module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Reference.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus.Vacuum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Balance

/-! The projection onto the conditional column reduces the physical
space. This follows from its vacuum vector by cyclicity in the
distant hole and the projection identity on each finite layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Reference

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open Equator.Loop.Time.Light.Plane (nested nested_le Hilbert realize origin localNet)
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Product.Reset
open Planar.Recovery.Plane.Arm.Law (root bits reference Words)
open Planar.Recovery.Plane.Arm.Collar (pairVector Reads predicted)
open Planar.Recovery.Plane.Hole (Reading)
open scoped Classical Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {X Y : Set ℂ}

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Equator.Loop.Time.Light.Plane.realize hν v₀ τ
local notation "Ω" => Equator.Loop.Time.Light.Plane.origin hν v₀ τ

open Equator.Loop.Time.Light.Recover (pullback)
open Equator.Loop.Time.Light.Plane (localNet)
open scoped InnerProductSpace

theorem reset_square (L : Ultrafilter Index) (a : ℕ → Spacing) {X Z : Set ℂ} (hd : Disjoint X Z) :
    Ultra.operator L (reset a X Z hd) * Ultra.operator L (reset a X Z hd) =
      Ultra.operator L (reset a X Z hd) := by
  symm
  refine Ultra.operator_mul L (.of_forall fun p => ?_)
  exact (Hole.Project.T_mul_self (Hole.Assembly.single_normal (Hole.Layer.law p)
    (Law.bits_le a X p) (Law.bits_le a Z p) (Law.bits_disjoint a X Z p hd))).symm

include r hν hS ha hl hn hu hW ht he in
theorem projection {b : ℝ} (d : Layout.Drawing ρ ν μ π G a b X Y) :
    let T := Ultra.operator V (reset a X (X ∪ Y)ᶜ (Annulus.hole_ring X Y))
    (∃ x : Hilbert hν v₀ τ, P x = T (P Ω) ∧ x ∈ Thermal.Dose.Transport.Physical.upper hν hW τ ∧
      ∀ y ∈ Thermal.Dose.Transport.Physical.upper hν hW τ, (⟪x,y⟫_ℂ).re = 0 → y = 0) ∧
    ∀ y, ∃ w, T (P y) = P w := by
  intro T
  obtain ⟨B,R,D,E,h⟩ := d.auxiliary
  obtain ⟨x,hx⟩ := Annulus.reset_range r hν hS ha hl hn hu hW ht he d.exhaust
  refine ⟨⟨x,hx,reset_strict r hν hS ha hl hn hu hW ht he h hx⟩,?_⟩
  let N := localNet hν v₀ τ
  have hdense : Dense {y : Hilbert hν v₀ τ | ∃ A ∈ N B, y = A Ω} := by
    intro y
    refine closure_mono ?_ (Planar.Recovery.Plane.Physical.cyclic hν hS ha hl hn hu hW ht he B
      h.second.open_hole h.nonempty_second y)
    rintro _ ⟨A,rfl⟩
    exact ⟨A.val,A.property,rfl⟩
  have hm : pullback P T ∈ N D := (Product.Physical.local_reset hν hS ha hl hn hu hW ht he
    h.first.hole_ring h.second.hole_ring h.window_first h.window_second h.open_first h.open_second
    h.bounded_first h.bounded_second h.inside_first h.inside_second h.windows).mem
  have hDB : Disjoint D B := h.windows.mono subset_closure
    ((Set.subset_union_left.trans subset_closure).trans (h.inside_second.trans subset_closure))
  have hb := (Equator.Loop.Time.Light.Symmetry.ambient hν hS ha hl hn hu hW ht he).localize
    h.second.open_hole hDB hm
  have hs : pullback P (T*T) ∈ (N B).commutant := by
    rw [show T*T = T from reset_square _ _ _]
    exact hb
  have hi := Reduces.of_vacuum hdense (reset_self a _ _ h.first.hole_ring V) hb hs hx.symm hm
  exact fun y => ⟨_,hi.act y⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Reference
end
