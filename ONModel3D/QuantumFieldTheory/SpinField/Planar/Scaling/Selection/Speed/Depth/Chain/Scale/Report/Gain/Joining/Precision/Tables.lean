module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Tables
import Mathlib.Tactic.Positivity

/-! A coarse observation reads the entire fine box of its descendants.
Apply the growing-box estimate with an enlarged slope and combine it
with the uniform row error on the same process. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset Reference Carrier
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open History (Stage)
open Carrier.Balance (Book)
open Joining.Projection (Bounds)
open Joining.Passage (Process Tables)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m M : ℕ} {a : Bounds} {r : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {q : Letters A} {hq : Trace.Strict q} {β : Group3 →* Equiv.Perm A}
    {x : Process β a t s} {B : ℝ}

def RowsAt (x : Process β a t s) (B : ℝ) (M : ℕ) (C : ℝ) : Prop :=
  ∀ i : ℕ, ∀ w,
    ∑ y, |(rule (x.interior i) 0 w).mass y - (r.kernel w).mass y| ≤ C*((B^M)⁻¹)^i

theorem BoxesAt.tables {D E F : ℝ}
    (h : BoxesAt x.strict hq B M ((D+1)*width m + m) E)
    (hr : RowsAt x B M F) (hB : 1 < B) (hD : 0 ≤ D) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (i n : ℕ) (hn : n ≤ ⌈D*(1+(i:ℝ))⌉₊) :
    Tables x hq i n ((E+F)*((B^M)⁻¹)^i) := by
  have hB' : 0 < B := zero_lt_one.trans hB
  exact ⟨by positivity,Transport.Near.mono (h i _ (enlarge_linear m hD hn))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hF) (by positivity)),
    fun w => (hr i w).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE) (by positivity))⟩

def Rows (x : Process β a t s) (B : ℝ) (M : ℕ) : Prop :=
  ∃ C > (0:ℝ), RowsAt x B M C

theorem Boxes.tables (h : Boxes x.strict hq B M) (hr : Rows x B M) (hB : 1 < B)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ C > (0:ℝ), ∀ i n : ℕ, n ≤ ⌈D*(1+(i:ℝ))⌉₊ →
      Tables x hq i n (C*((B^M)⁻¹)^i) := by
  obtain ⟨E,hE,he⟩ := h ((D+1)*width m + m) (by positivity)
  obtain ⟨F,hF,hf⟩ := hr
  exact ⟨E+F,add_pos hE hF,BoxesAt.tables he hf hB hD hE.le hF.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
