module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Setting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Result
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Choose any factorization of the long ratio into periods. The template unit may then be chosen as any sufficiently small inverse power of that period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical Filter
open Eliminate (low Label)
open Equator.Rigid (normalizedKernel)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Mobius.Table (Outside diagram)
open Mobius.Table.Annular (kit)
open Diagram (Graph)

variable {Q : FieldLaw 2} {Δ a b β A B C : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r j : ℕ}
    {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    {c : κ → Label a b →₀ ℝ} {d : κ → Outside →₀ ℝ}

/-- Fix the two lists of labels and the cost, before choosing units and
any tuning of the response. -/
def configure (Δ A : ℝ) (c : κ → Label a b →₀ ℝ) (d : κ → Outside →₀ ℝ)
    (hβ : 1 < β) (hj : j ≠ 0) (hC : 0 < C) : Setting κ a b where
  period := β
  period_gt := hβ
  long := j
  long_pos := hj
  protect := A
  cost := C
  cost_pos := hC
  dimension := Δ
  inner := c
  outer := d

namespace Ready

theorem result (h : Ready s e c d A B) (hβ : 1 < β) (hj : j ≠ 0) (hB : β^j = B)
    (hC : 0 < C) (hb : Diagram.Weight.Bound C (fun ω : Graph A B =>
      diagram (normalizedKernel Q) Δ (kit e c d) B ω.2.val)) :
    let z := configure Δ A c d hβ hj hC
    ∀ᶠ l : ℕ in atTop, ∀ N : Tuning κ, N.finer ≠ 0 → (z.frame l 0 le_rfl).Soft N →
      ∀ᶠ K : ℝ in atTop, ∃ hK : 0 ≤ K, Nonempty (Result s e u y c d (z.frame l K hK) N) := by
  subst B
  intro z
  have hg : 4 * Real.exp 1 ≤ β^j := by
    have hA := pow_le_pow_left₀ (by norm_num) h.protect 2
    linarith only [Real.exp_one_lt_three,hA,h.ratio]
  filter_upwards [z.fit_annular h.inner.radius h.protect h.ratio hg] with l hf N hn hs
  filter_upwards [eventually_ge_atTop (0:ℝ),z.paid (hf 0 le_rfl) hs] with K hK hp
  exact ⟨hK,h.calibration u y hb (hf K hK) hs (hp hK) hn
    (z.prints l hK _ (fun _ => rfl) (fun _ => rfl))⟩

end Ready

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
