module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Ring

/-! The actual support of a repeated private update stays within the
same odd box as the physical chain. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Reference
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] {m L : ℕ} {V : Finset Site}

private theorem support_mono {b : ℕ} (K : Channel b A) {U V : Finset Site} (h : U ⊆ V) :
    K.support U ⊆ K.support V := by
  intro x hx
  obtain ⟨i,hi,hw⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨i,h hi,hw⟩

theorem support_box (K : Channel (width m) A) (hk : Meet.Mixing.Interior K)
    (k : ℕ) (hV : V ⊆ box L) : K.support^[k] V ⊆ box (radius m L k) := by
  induction k with
  | zero => exact hV
  | succ k ih =>
    rw [Function.iterate_succ_apply',radius]
    have he : Tree.combine (radius m L k) m = Tree.combine m (radius m L k) := by
      unfold Tree.combine width
      ring
    rw [← he]
    exact (support_mono K ih).trans (Meet.Terminal.support hk _)

private theorem width_radius (m L k : ℕ) : width (radius m L k) = width L * (width m)^k := by
  induction k with
  | zero => simp [radius]
  | succ k ih => rw [radius,Tree.width_combine,ih,pow_succ,mul_assoc]

theorem support_size (K : Channel (width m) A) (hk : Meet.Mixing.Interior K)
    (k : ℕ) (hV : V ⊆ box L) :
    ((K.support^[k] V).card : ℝ) ≤ ((width L:ℝ)*(width m:ℝ)^k)^3 := by
  calc
    _ ≤ ((box (radius m L k)).card:ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (support_box K hk k hV))
    _ = _ := by
      rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
      change (↑(width (radius m L k)^3):ℝ) = _
      rw [width_radius,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow]

theorem support_norm (K : Channel (width m) A) (hk : Meet.Mixing.Interior K)
    (k : ℕ) (hV : V ⊆ box L) {x : Site} (hx : x ∈ K.support^[k] V) :
    ‖x‖ ≤ (width L:ℝ)*(width m:ℝ)^k := by
  calc
    _ ≤ (radius m L k:ℝ) := Critical.mem_box_norm.mp (support_box K hk k hV hx)
    _ ≤ (width (radius m L k):ℝ) := Nat.cast_le.mpr (by unfold width; omega)
    _ = _ := by rw [width_radius,Nat.cast_mul,Nat.cast_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
