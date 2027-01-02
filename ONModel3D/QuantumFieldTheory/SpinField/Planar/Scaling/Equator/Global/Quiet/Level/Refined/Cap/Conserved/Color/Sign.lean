module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Single.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Word
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The internal reflection which fixes the selected magnetic component kills any separated word containing a single occurrence of the other component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Color

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension magneticExtension_spin)
open Stress.Geometry
open Stress.Insertion.Radial hiding factor
open Equator.Rigid (normalizedKernel normalizedLaw)
open Selection.Network.Flow (Spectrum)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Letter.Packet.Field.Annulus.Symmetry (Internal factor factor_append kernel_sign)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} {m i : Fin 2} {n k : ℕ}
    {x : Point 2} {y : Config 2 n} (s : System Q Δ) (h : Spectrum Q Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)


open Recovery.Letter.Restart.Symmetry (Signed)

def mirror : Internal := ⟨1,fun j => decide (j = 1)⟩

theorem perm (l : Fin n → Fin 2) : mirror.perm ∘ l = l := rfl

theorem factor_zero (n : ℕ) : factor mirror (fun _ : Fin n => 0) = 1 := by
  simp [factor,Signed.sign,mirror]

theorem factor_cross {l : Fin 1 → Fin 2} (hl : l 0 ≠ m) :
    factor mirror (Fin.cons m l) = -1 := by
  rw [show factor mirror (Fin.cons m l) = mirror.sign m * mirror.sign (l 0) from
    Fin.prod_univ_two (fun i => mirror.sign ((Fin.cons m l : Fin 2 → Fin 2) i))]
  generalize l 0 = i at *
  fin_cases m <;> fin_cases i <;> norm_num [Signed.sign,mirror] at *

include s h in
theorem zero {l : Fin n → Fin 2} (hl : factor mirror l = -1) (hy : Function.Injective y) :
    spin G₀ n l y = 0 := by
  have he := kernel_sign s h.orthogonal mirror l hy
  change normalizedKernel Q n l y = factor mirror l * normalizedKernel Q n l y at he
  rw [hl,neg_one_mul] at he
  rw [spin,magneticExtension_spin]
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Color
end
