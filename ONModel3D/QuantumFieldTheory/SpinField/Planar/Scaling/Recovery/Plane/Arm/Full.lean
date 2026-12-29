module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Vacuum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Balance

/-! A full finite-layer exterior diagonal reduces the physical space
when it has the same vacuum action as an exterior magnetic reading. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal

open Critical Scaling Filter MeasureTheory
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Recover (pullback)
open Hole (Reading)
open Recovery.Plane.Embedding (j)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Light.Plane.realize hν v₀ τ
local notation "Ω" => origin hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "H" => Hilbert hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net P N J

/-- Full row diagonals agreeing in mean square with a magnetic exterior
reading have the same physical compression and preserve the sector. -/
theorem full_exterior {Y : Set ℂ} (hY : IsOpen Y) (hy : Y.Nonempty) (hb : Bornology.IsBounded Y)
    (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) (ho : Law.Outside V a Y f)
    (b : ℕ → Reading) (hb' : b ∈ side ρ π G a U Y)
    (hlim : Tendsto (fun p => ∑ w : Law.Words p, Law.mass p w * (f p w - (b p.1).wave p w)^2)
      V (𝓝 0)) :
    Reduces P D₀ (Law.op V f hf) ∧ pullback P (Law.op V f hf) = pullback P (Magnetic.op V b) := by
  obtain ⟨hstay, g, hg, hgb, hg'⟩ := hb'
  have hbred := exterior r hν hS ha hl hn hu hW ht he hY hy hstay hg hgb hg'
  have heq : Law.op V f hf (P Ω) = Magnetic.op V b (P Ω) := by
    rw [Light.Plane.realize_origin]
    exact Law.vacuum_eq_of_square V f hf b hlim
  have hvac := heq.trans (hbred.act Ω)
  have hcyc := Physical.cyclic hν hS ha hl hn hu hW ht he Y hY hy
  have hdense : Dense {x : H | ∃ A ∈ N Y, x = A Ω} := by
    intro x
    refine closure_mono ?_ (hcyc x)
    rintro _ ⟨A, rfl⟩
    exact ⟨A.val, A.property, rfl⟩
  have hremote := Law.remote hν hW τ he hY hb f hf ho
  have hread := remote hν hW τ he hY hb hstay
  have hcompression : pullback P (Law.op V f hf) = pullback P (Magnetic.op V b) :=
    orbit_ext hremote hread hdense (pullback_vector hvac)
  have hsq : pullback P (Law.op V f hf * Law.op V f hf) ∈ (N Y).commutant := by
    rw [Law.op_mul]
    exact Law.remote hν hW τ he hY hb _ _ (ho.mul ho)
  exact ⟨Reduces.of_vacuum hdense (Law.op_self V f hf) hremote hsq hvac
    (hcompression.symm ▸ hbred.mem), hcompression⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal
end
