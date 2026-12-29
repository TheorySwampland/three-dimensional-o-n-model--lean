module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Exterior.Rectangle

/-! Two prescribed vectors suffice to put the shifted operator in the translated local algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light (Index mesh)
open Light.Ultra (operator operators vector)
open Light.Plane (nested nested_le Hilbert toWhole observe time count family Whole)
open Cone.Ray (Ambient smooth)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "J" => toWhole hν hW ht
local notation "τ" => time hν (nested_le U hW) ht
local notation "Ω" => Light.Plane.origin hν (nested_le U hW) ht
local notation "V∞" => nested U W
local notation "hV" => nested_le U hW

open Cone.Position
open Light.Plane (InRect Framed localNet)
open Light.Wave (Layer On)

local notation "obs" => observe hν hV ht
local notation "ρX" => Light.Edge.genuine ν W
local notation "L[" y "]" => shift hν hW ht y

theorem mem_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {A : E →L[ℂ] E}
    (h : ∀ x y, ∃ B ∈ M, A x = B x ∧ A y = B y) : A ∈ M := by
  rw [← M.commutant_commutant,VonNeumannAlgebra.mem_commutant_iff]
  intro C hc
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨B,hB,hx,hy⟩ := h x (C x)
  change C (A x) = A (C x)
  rw [hx,hy]
  exact DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hc B hB).symm x

theorem shift_cancel (y : ℂ) (x : H) : L[y] (L[-y] x) = x := by
  change (L[y] * L[-y]) x = x
  rw [← shift_add,add_neg_cancel,shift_zero]
  rfl


theorem observation (y : ℂ) (D : Set ℂ) (hd : IsOpen D) (P : Light.Patch)
    (X : operators Layer) (hP : InRect V∞ t ((·+y) ⁻¹' D) P) (hX : On V∞ P X) :
    L[y] * obs X * L[-y] ∈ localNet hν hV ht D := by
  have hf := hP.framed
  obtain ⟨a,b,hab,hp⟩ := hP
  let B (i : ℕ) := Light.Edge.region t i a b
  have hb : InRect V∞ t ((·+y) ⁻¹' D) (fun i _ => B i) :=
    ⟨a,b,hab,.of_forall fun p z hz => (Light.Edge.mem_region t p.1 a b z).mp hz⟩
  have hr : ∀ᶠ i in U, Light.Plane.rowOn W X i (B i) :=
    Light.Edge.rowOn_of_window hW (Light.Plane.compact_rectangle a b) hp hX
  apply mem_pair
  intro x z
  obtain ⟨K,T,hT,he⟩ := select_pair hν hW ht hr (J (L[-y] x)) (J (L[-y] z))
  obtain ⟨hq,Y,hY,hy⟩ := carry hν hW ht y hd hb hT
  refine ⟨obs Y, Light.Plane.observe_mem hν hV ht hq hY, ?_, ?_⟩

  · have hx := compare hν hW ht y hf hq.framed hX hY hy (L[-y] x)
      (fun s hs => (he s hs).1)
    rw [shift_cancel] at hx
    exact hx
  · have hz := compare hν hW ht y hf hq.framed hX hY hy (L[-y] z)
      (fun s hs => (he s hs).2)
    rw [shift_cancel] at hz
    exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
