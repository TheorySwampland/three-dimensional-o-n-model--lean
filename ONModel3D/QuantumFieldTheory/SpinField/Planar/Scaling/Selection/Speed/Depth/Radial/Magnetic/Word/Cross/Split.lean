module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Weight

/-! Assign a signed interaction center to at most one gap. The
retained factor is a product over exactly the surviving labels,
with all unassigned centers kept in the common factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open Reference Reference.LocalTest Critical
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ}
    {Q : FieldLaw 2} {Δ : ℝ} {v : Letter.Packet.Field.Model Q Δ m A}
    {L : Module.Dual ℝ (regular v.fixed)}
open Moment (size size_nonneg)
open Insertion (crop crop_supported)


open Reference.Action.Series
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Magnetic.Word.Density (weight_nonneg weight_mul)


open Insertion (Close)
open Insertion.Variation (local_size)

open Module MvPowerSeries
open Profile (Realizes scalar)
open Letter.Center (reading)
open Letter.Period (StationaryCoordinates)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing read_box complexSeries)
open WordJet (Direction testNorm)
variable {r : ℕ} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}
    {M : ℕ}

local notation "R" => MvPowerSeries (Fin r) ℝ


variable (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)

open Exterior (piece link retained multiplier piece_mul all_retained)
open WordJet.Shield (weight)
variable {I : Type} [Fintype I]

def fiber (D : ℕ) (tag : Site → Option I) (i : Option I) :=
  (box D).filter fun u => tag u = i

def kept (D : ℕ) (tag : Site → Option I) (S : Finset I) :=
  (box D).filter fun u => tag u ∈ S.insertNone

section
variable (a ρ)

def part (D : ℕ) (tag : Site → Option I) (i : I) (x : Exterior.sheet D A) :=
  link a ρ (piece s D (fiber D tag (some i)) x)
end

omit [Fintype I] in
include hr ha in
theorem part_zero (D : ℕ) (tag : Site → Option I) (i : I) (x : Exterior.sheet D A) :
    PowerSeries.constantCoeff (part a ρ D tag i x) = 1 := by
  rw [part,Exterior.link_zero hr ha,Exterior.piece_zero]

omit [Fintype I] in
theorem kept_insert (D : ℕ) (tag : Site → Option I) (i : I) (S : Finset I) :
    kept D tag (insert i S) = kept D tag S ∪ fiber D tag (some i) := by
  ext x
  cases h : tag x <;> simp [kept,fiber,h,or_comm,and_or_left]

omit [Fintype I] in
theorem retained_product (D : ℕ) (tag : Site → Option I) (S : Finset I) (x : Exterior.sheet D A) :
    retained a ρ D (kept D tag S) x = retained a ρ D (fiber D tag none) x *
      ∏ i ∈ S, part a ρ D tag i x := by
  induction S using Finset.induction_on with
  | empty =>
    have he : kept D tag ∅ = fiber D tag none := by
      ext z
      cases h : tag z <;> simp [kept,fiber,h]
    rw [he,prod_empty,mul_one]
  | @insert i S hi ih =>
    have hd : Disjoint (kept D tag S) (fiber D tag (some i)) := by
      refine disjoint_left.mpr fun z hz hz' => hi ?_
      have hm := (mem_filter.mp hz).2
      rw [(mem_filter.mp hz').2] at hm
      exact some_mem_insertNone.mp hm
    rw [kept_insert,prod_insert hi,mul_comm (part a ρ D tag i x),← mul_assoc,← ih]
    unfold retained part
    rw [piece_mul s (U := kept D tag S) (W := fiber D tag (some i)) (filter_subset ..) (filter_subset ..) hd,map_mul,mul_assoc]

theorem complete (D : ℕ) (tag : Site → Option I) : kept D tag univ = box D := by
  ext i
  simp [kept]

theorem retained_weight (D : ℕ) (tag : Site → Option I) (J : Finset I)
    {Ω : Type} (f : Ω → Exterior.sheet D A) :
    WordJet.Shield.weight univ (fun i => part a ρ D tag i ∘ f)
      (retained a ρ D (fiber D tag none) ∘ f) J =
        retained a ρ D (kept D tag (univ \ J)) ∘ f := by
  funext x
  exact (retained_product ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
