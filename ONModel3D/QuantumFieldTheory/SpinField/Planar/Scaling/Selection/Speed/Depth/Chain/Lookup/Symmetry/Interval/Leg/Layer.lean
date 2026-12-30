module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Limit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The signed permutation symmetries force the two-color response
matrix to be scalar. Its trace coefficient is exactly the full
leading odd projection under radial evolution. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical hiding halfTurn
open Reference MeasureTheory Stress Filter
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Letter.Packet.Field.Annulus.Symmetry (action Internal halfTurn)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits Signed)
open Stress.Fusion.Odd
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {A : Type} [Fintype A]
    {φ : Group3 →* Equiv.Perm A} {W : Reader (A × Tag.Bits)}
    (s : System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))

include ho in
theorem Cell.change (h : Cell (bits φ) W) (u : Internal) (i j : Fin 2) :
    entry s W i j = u.sign i * u.sign j * entry s W (u.perm i) (u.perm j) := by
  have he := (Selection.Letter.Packet.Field.Annulus.Symmetry.action s ho (1,u)).inner_map_map
    (read s (vector Q W i)) (Magnet.state (normalizedKernel Q) Δ j)
  rw [h.action s ho,action_state,real_inner_smul_left,real_inner_smul_right] at he
  rw [entry,entry,amplitude_eq,amplitude_eq,← he]
  ring

include ho in
theorem Cell.entries (h : Cell (bits φ) W) (i j : Fin 2) :
    entry s W i j = if j = i then coefficient s W else 0 := by
  let f : Internal := ⟨1,fun k => decide (k = 0)⟩
  let u : Internal := ⟨Equiv.swap 0 1,fun _ => false⟩
  have h₀ : entry s W 0 1 = -entry s W 0 1 := by
    simpa [f,Signed.sign] using h.change s ho f 0 1
  have h₁ : entry s W 1 0 = -entry s W 1 0 := by
    simpa [f,Signed.sign] using h.change s ho f 1 0
  have h₂ : entry s W 0 0 = entry s W 1 1 := by
    simpa [u,Signed.sign] using h.change s ho u 0 0
  fin_cases i <;> fin_cases j <;> simp [coefficient] <;> linarith

include ho in
theorem Cell.odd (h : Cell (bits φ) W) (i : Fin 2) :
    weight Δ • read s (vector Q W i) ∈ Thermal.Dose.Leg.odd (normalizedKernel Q) Δ := by
  apply Depth.Radial.Magnetic.Spin.odd_of_half s ho
  rw [map_smul,h.action s ho]
  change weight Δ • ((-1:ℝ) • read s (vector Q W i)) = _
  rw [neg_one_smul,smul_neg]

include ho in
theorem Cell.projected (h : Cell (bits φ) W) (i : Fin 2) :
    Magnet.projection (normalizedKernel Q) Δ (weight Δ • read s (vector Q W i)) =
      coefficient s W • Magnet.state (normalizedKernel Q) Δ i := by
  have he (j : Fin 2) : ⟪weight Δ • read s (vector Q W i),Magnet.state (normalizedKernel Q) Δ j⟫ =
      if j = i then coefficient s W else 0 := by
    rw [real_inner_smul_left,← amplitude_eq]
    exact h.entries s ho i j
  simp [Magnet.projection,he,ite_smul]

include ho in
theorem Cell.remainder (h : Cell (bits φ) W) (hf : Full (normalizedKernel Q) Δ) (i : Fin 2) :
    weight Δ • read s (vector Q W i) - coefficient s W • Magnet.state (normalizedKernel Q) Δ i ∈
      (Stress.Insertion.Radial.Band (magneticExtension (normalizedKernel Q)) Δ Δ)ᗮ := by
  rw [← h.projected s ho i]
  exact s.geometry.orthogonal hf (h.odd s ho i)

include ho in
theorem Cell.leading (h : Cell (bits φ) W) (hf : Full (normalizedKernel Q) Δ) (hd : 0 ≤ Δ)
    (i : Fin 2) :
    Tendsto (fun t => Layer.normalized (magneticExtension (normalizedKernel Q)) Δ t
      (weight Δ • read s (vector Q W i))) (𝓝[>] 0)
      (𝓝 (coefficient s W • Magnet.state (normalizedKernel Q) Δ i)) := by
  rw [← h.projected s ho i]
  exact s.geometry.odd_limit hf hd (h.odd s ho i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
