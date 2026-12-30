module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Vacuum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Codes

/-! An exterior event can be read in every chart with a smaller hole.
The local cyclic vector makes its reading independent of the chart. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

open Critical MeasureTheory
open Thermal.Dose.Transport.Physical
open Loop.Time.Lower.Frame (Sector Marks outside generated)
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Footprint (J_mono)
open Planar.Recovery.Plane.Arm.Collar (Codes)
open Planar.Recovery.Plane.Arm.Product (Code)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)

structure Face (μ : FieldLaw 2) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  net : Set ℂ → VonNeumannAlgebra H
  D : VonNeumannAlgebra H
  cone : Set H
  j : space μ →ₗᵢ[ℂ] H
  Ω : H
  sector : Sector Ω net D j
  masa : D.commutant = D
  positive : Ω ∈ cone

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {μ : FieldLaw 2} {a : Face μ H} {b : Face μ K} {X Y Z Z' : Set ℂ}

/-- The action on every magnetic exterior event of one hole. -/
def Carries (a : Face μ H) (b : Face μ K) (U : H ≃ₗᵢ[ℂ] K) (Z : Set ℂ) : Prop :=
  ∀ S, MeasurableSet[outside μ Z] S → ∀ A ∈ (a.net Z).commutant, ∀ A' ∈ (b.net Z).commutant,
    Marks a.j S (A a.Ω) → Marks b.j S (A' b.Ω) → ∀ x, U (A x) = A' (U x)

theorem Carries.mono {U : H ≃ₗᵢ[ℂ] K} (h : Carries a b U Z) (hz : Z ⊆ Z') : Carries a b U Z' := by
  intro S hS A hA A' hA'
  have hm : outside μ Z' ≤ outside μ Z := J_mono (Set.compl_subset_compl.mpr (closure_mono hz))
  exact h S (hm S hS) A (anti (a.sector.ambient.generated.mono hz) hA)
    A' (anti (b.sector.ambient.generated.mono hz) hA')

variable {B : Board a.net a.D a.cone X Y} {B' : Board b.net b.D b.cone X Y} {C : Codes μ X Y}

theorem carries_first (hB : B.Recorded a.Ω a.j C) (hB' : B'.Recorded b.Ω b.j C)
    (h : B.T.law = B'.T.law) (ho : IsOpen X) (hn : X.Nonempty) : Carries a b (join B B' h) X := by
  intro S hS A hA A' hA' hx hy x
  obtain ⟨T, hT, he⟩ := generated (μ := μ) (Y := X) (C.generates_x 1) S hS
  have hs : MeasurableSet ((sideB : Code × Code × Code → _) ⁻¹' (Prod.snd ⁻¹' T)) :=
    sideB_measurable (measurable_snd hT)
  have he' : S =ᵐ[μ.toMeasure] {φ | (C.c φ, C.x 0 φ, C.x 1 φ) ∈ sideB ⁻¹' (Prod.snd ⁻¹' T)} := he
  have e₁ := a.sector.unique ho hn hA (B.second _ (measurable_snd hT)) he' hx (hB.marks _ hs)
  have e₂ := b.sector.unique ho hn hA' (B'.second _ (measurable_snd hT)) he' hy (hB'.marks _ hs)
  rw [e₁, e₂]
  exact join_cut B B' h _ hs x

theorem carries_second (hB : B.Recorded a.Ω a.j C) (hB' : B'.Recorded b.Ω b.j C)
    (h : B.T.law = B'.T.law) (ho : IsOpen Y) (hn : Y.Nonempty) : Carries a b (join B B' h) Y := by
  intro S hS A hA A' hA' hx hy x
  obtain ⟨T, hT, he⟩ := generated (μ := μ) (Y := Y) (C.generates_x 0) S hS
  have hs : MeasurableSet ((sideA : Code × Code × Code → _) ⁻¹' (Prod.snd ⁻¹' T)) :=
    sideA_measurable (measurable_snd hT)
  have he' : S =ᵐ[μ.toMeasure] {φ | (C.c φ, C.x 0 φ, C.x 1 φ) ∈ sideA ⁻¹' (Prod.snd ⁻¹' T)} := he
  have e₁ := a.sector.unique ho hn hA (B.first _ (measurable_snd hT)) he' hx (hB.marks _ hs)
  have e₂ := b.sector.unique ho hn hA' (B'.first _ (measurable_snd hT)) he' hy (hB'.marks _ hs)
  rw [e₁, e₂]
  exact join_cut B B' h _ hs x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic
