module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Definition

/-! A single positive weight handles the two actual, unnormalized four-hole densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Heat.Board.Pillow.Tile (even odd)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical Kronecker

open Balance (reflected)
open Balance.Heat.Board.Pillow (surface Active)
open Balance.Heat.Board.Time (interval)
open Balance.Joint.Column (Rank)
open Balance.Joint.Column.Layer (layer)
open Balance.Optimize (G)
open Pressure.Thermal.Pillow (four)
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

def MatePrice {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℝ) (w : ℝ) : Prop :=
  ∃ J : Matrix I I ℝ, J.PosDef ∧ Real.sqrt ((A*J).trace * (B*J⁻¹).trace) ≤ w

def Paid (n : ℕ) (d a b c : ℕ+) (L g : ℕ) (w : ℝ) : Prop :=
  MatePrice (Stretch.inner d a b c L g n) (Stretch.outer d a b c L g n) w

set_option maxHeartbeats 1400000 in
theorem paid (n : ℕ) (d a b c : ℕ+) (L k r : ℕ) {u v w : ℝ}
    (hu : Rank (interval (layer n d (length (alternate b c))) L) u)
    (hv : Rank (interval (layer n a (length (alternate b c))) L) v)
    (hc : let W := alternate d a
          let H := alternate b c
          let D := surface W H four
          let E := surface W H (fourᶜ)
          let γ := pairing W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
          let T := reflected (D.layer n)
          let S := reflected (E.layer n ∘ ports n γ)
          ∃ z : ℝ, 4 * (T^k).trace^2 * (S^k).trace^2 * ((u*u)*(v*v)) < z ∧
            ‖T‖^r * ‖S‖^r * z^2 ≤ w) :
    Paid n d a b c L (4*k+r) w := by
  let W := alternate d a
  let H := alternate b c
  let D := surface W H four
  let E := surface W H (fourᶜ)
  let γ := pairing W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
  let A := D.layer n
  let B := E.layer n ∘ ports n γ
  have hp : Matched n d a (length H) A B := physical n d a b c
  have hA : (reflected A).PosSemidef := (inner_transfer d a b c n).1
  have hB : (reflected B).PosSemidef := (outer_transfer d a b c n).1
  have hw := test n d a (length H) A B hp hA hB L k r hu hv hc
  unfold Paid MatePrice
  rw [Stretch.inner_gram,Stretch.outer_gram]
  exact time d a b c L (4*k+r) n hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
