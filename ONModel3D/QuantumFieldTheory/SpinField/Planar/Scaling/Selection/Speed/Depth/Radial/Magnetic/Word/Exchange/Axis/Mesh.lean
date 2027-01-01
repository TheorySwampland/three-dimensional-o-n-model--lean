module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Unit

/-! Choose the finer exact reference spacing. It also approximates the coarser distance within one unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis

open Critical Filter Finset Real MeasureTheory NonGaussian WordJet PowerSeries
open TreeJet
open Stress.Fixed Stress.Fixed.Construction
open Mesh.Root.Block (width width_pos center)
open Recovery.Letter
open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine width_combine one)
open Chain.Scale.Report.Gain.Carrier (reader)
open UniqueCFT.Report (Law)
open Survey (axis thickness span extentBox Index referenceMass)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {Z : Finset Site} {L m j g D E : ℕ}
    {P : Sensor (A × Tag.Bits) 0 L} {Q : Sensor (A × Tag.Bits) 0 (combine m L)}
    {K : Reference.Channel (width m) (A × Tag.Bits)}
    {F : TreeJet.Model (↥Z → A × Tag.Bits)} {w w' : List Signal.Mark}
    {p q : Reference.Letters (A × Tag.Bits)} {x : Site} {ζ c B H γ : ℝ}
    {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ} {β : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {u u' : Direction}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z
local notation "A₀" => A × Tag.Bits
local notation "V" => reader P
local notation "W" => reader Q

theorem mesh (hE : 0 < E) (hl : width m*D ≤ E) (hu : E < width m*(D+1)) (L : ℕ) :
    ∃ q : Spacing, meshRadius q = E*width L ∧
      |q.val⁻¹/width L - (E:ℝ)| ≤ 1 ∧
      |q.val⁻¹/width (combine m L) - (D:ℝ)| ≤ 1 := by
  have h₀ : 0 < (width L:ℝ) := Nat.cast_pos.mpr (width_pos L)
  have h₁ : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  let q : Spacing := ⟨(((E*width L:ℕ):ℝ))⁻¹,inv_pos.mpr (Nat.cast_pos.mpr
    (Nat.mul_pos hE (width_pos L)))⟩
  have he : q.val⁻¹ = ((E*width L:ℕ):ℝ) := inv_inv _
  have ht : meshRadius q = E*width L := by
    change max 1 ⌊q.val⁻¹⌋₊ = _
    rw [he,Nat.floor_natCast,max_eq_right (Nat.mul_pos hE (width_pos L))]
  refine ⟨q,ht,?_,?_⟩
  · rw [he,Nat.cast_mul,mul_div_cancel_right₀ _ h₀.ne',sub_self,abs_zero]
    exact zero_le_one
  have h₂ : (width m:ℝ)*D ≤ E := by exact_mod_cast hl
  have h₃ : (E:ℝ) ≤ width m*(D+1:ℝ) := by exact_mod_cast hu.le
  rw [he,width_combine,Nat.cast_mul,Nat.cast_mul,mul_comm (width L:ℝ),
    mul_div_mul_right _ _ h₀.ne',abs_le]
  constructor
  · have := (le_div_iff₀ h₁).mpr ((mul_comm _ _).le.trans h₂)
    linarith
  have := (div_le_iff₀ h₁).mpr (h₃.trans_eq (mul_comm _ _))
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis
end
