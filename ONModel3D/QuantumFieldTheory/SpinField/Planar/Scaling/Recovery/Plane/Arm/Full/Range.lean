module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Compress
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Balance

/-! An exterior diagonal whose action on the vacuum stays physical agrees
on the entire physical space with a magnetic reading of the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal

open Critical Scaling Filter MeasureTheory StatisticalMechanics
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
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net P N J

theorem reduces_of_range {Y : Set ℂ} (hY : IsOpen Y) (hy : Y.Nonempty) (hb : Bornology.IsBounded Y)
    (hreg : Regular ρ ν μ π G a Y) (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1)
    (ho : Law.Outside V a Y f) (h : Law.op V f hf (P Ω) ∈ Set.range P) :
    ∃ b ∈ side ρ π G a U Y, Reduces P D₀ (Magnetic.op V b) ∧ Reduces P D₀ (Law.op V f hf) ∧
      ∀ x, Law.op V f hf (P x) = Magnetic.op V b (P x) := by
  obtain ⟨b, hbs, hcomp, hred⟩ := compress r hν hS ha hl hn hu hW ht he hY hy hb hreg f hf ho
  obtain ⟨x₀, hx₀⟩ := h
  have hdense : Dense {x : Hilbert hν v₀ τ | ∃ A ∈ N Y, x = A Ω} := by
    intro x
    refine closure_mono ?_ (Physical.cyclic hν hS ha hl hn hu hW ht he Y hY hy x)
    rintro _ ⟨A, rfl⟩
    exact ⟨A.val, A.property, rfl⟩
  have hsq : pullback P (Law.op V f hf * Law.op V f hf) ∈ (N Y).commutant := by
    rw [Law.op_mul]
    exact Law.remote hν hW τ he hY hb _ _ (ho.mul ho)
  have hf' : Reduces P D₀ (Law.op V f hf) := Reduces.of_vacuum hdense (Law.op_self V f hf)
    (Law.remote hν hW τ he hY hb f hf ho) hsq hx₀.symm (hcomp.symm ▸ hred.mem)
  exact ⟨b, hbs, hred, hf', fun x => by rw [hf'.act, hred.act, hcomp]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal
end
