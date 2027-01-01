module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Column

/-! The same measured outer row approximates its physical pairing with every bounded previous input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open StatisticalMechanics (move)
open Meet.Marker (word mix rest)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {μ : ProbabilityMeasure Ω} {x : Site} {n r : ℕ}
    {H X Y : Observable} {C D K η : ℝ}

open Reference Network
open Network.Flow.Mark (Book)
open Network.Diagram (Chain)
open Layout (point sensor largeWall siteAt physical)
open Magnetic.Word.Geometry (Allowed scene Accurate Spaced)
open QFTInfra.Foundation (Point radius)
open Recovery.Letter (Sensor)
open Mesh.Root.Block (width)
variable {A κ : Type} [Fintype A] {m j N L B k : ℕ}
    {K₀ : Channel (width m) A} {F : Flow.Frame κ} {t : F.Tone} {b : Book κ}
    {R ρ : Spacing} {T ε ξ : ℝ} {i : Chain (Contact.form t)}
    {u : Cut.Atom (Contact.form t)} {hν : IsFreeBoundaryState betaChi μ}
local notation "R₀" => sensor m N ρ j
local notation "S₀" => box (Survey.extentBox m j)
local notation "n₀" => Cut.Lattice.wall R T B (scene t) i k

variable (h : Entry.Context K₀ N R ρ b t j ε)
    (hk : k < (Contact.form t).2.2 i+1)
    (P : Sensor A 0 L)

local notation "F₀" => Report A m N ρ b t j

open Magnetic.Word.Geometry (site)
open Layout (diameter)
local notation "U₀" => R₀ (point b t j u)
local notation "w₀" => largeWall ρ b T t u
local notation "y₀" => siteAt R T B t u

variable {P h} {f : Report A m N ρ b t j}
    (d : Data h hν P T B f D η)
    {d₀ : ℕ} {U : ℝ} (hb : (b.scheme (Contact.form t)).Bounded d₀ U)
include d hb

theorem row (z : κ) (hh : Test H K) (hx : DependsOn H (box n₀ : Set Site)) :
    |∫ σ, ((Short.outer hν R b.unit b.base b.right n₀ z).val -
      outside h hk P T B z f) σ * H σ ∂μ.toMeasure| ≤ loss d₀ U 1 D * η * K := by
  obtain ⟨hl,hv⟩ := length_rear hb hk z
  rw [outer_eq hν,outside]
  have hD := d.bound
  have he := d.error
  have hK := (abs_nonneg _).trans (hh.2 (exterior 0))
  refine le_trans (signed_outer
    (fun w => actual_bounded hν R b T B i k w.val.val w.val.val.outer)
    (fun w => (h.rear hk z w).read.shifted_bounded P _ _) hv
    (show 0 ≤ (d₀:ℝ) * (η * (D^d₀ * K)) by positivity) ⟨hh.1,K,hh.2⟩ ?_) (le_of_eq ?_)
  · intro w
    have hu := outer_pattern (h.rear hk z w) d hk (h.margin.outer z w)
      (fun l => w.val.val.outside l) (fun l => (Flow.Pattern.inverted_high w.val l).2.le)
      hh hx
    refine hu.trans (mul_le_mul (Nat.cast_le.mpr (hl w)) ?_ (by positivity) (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hD (hl w)) hK) he
  unfold loss
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
