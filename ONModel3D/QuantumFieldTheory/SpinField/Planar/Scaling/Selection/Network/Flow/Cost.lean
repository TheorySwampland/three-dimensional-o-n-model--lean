module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Configure
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The lattice price is determined only after the common leg unit.
The fit inequalities are independent of that price. -/

public section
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

theorem Ready.after_unit (h : Ready s e c d A B) (hβ : 1 < β) (hj : j ≠ 0)
    (hB : β^j = B) :
    ∀ᶠ l : ℕ in atTop, ∀ C : ℝ, ∀ hC : 0 < C,
      Diagram.Weight.Bound C (fun ω : Graph A B =>
        diagram (normalizedKernel Q) Δ (kit e c d) B ω.2.val) →
      let z := configure Δ A c d hβ hj hC
      ∀ N : Tuning κ, N.finer ≠ 0 → (z.frame l 0 le_rfl).Soft N →
        ∀ᶠ K : ℝ in atTop, ∃ hK : 0 ≤ K, Nonempty (Result s e u y c d (z.frame l K hK) N) := by
  subst B
  have hg : 4 * Real.exp 1 ≤ β^j := by
    have hA := pow_le_pow_left₀ (by norm_num) h.protect 2
    linarith only [Real.exp_one_lt_three,hA,h.ratio]
  let t := configure Δ A c d hβ hj zero_lt_one
  filter_upwards [t.fit_annular h.inner.radius h.protect h.ratio hg] with l hf C hC hb z N hn hs
  have fit (K : ℝ) (hK : 0 ≤ K) : Fit (z.frame l K hK) := by
    have f := hf K hK
    exact ⟨f.protect,f.ratio,f.growth,f.tiny,f.inner,f.outer,f.low,f.high⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),z.paid (fit 0 le_rfl) hs] with K hK hp
  exact ⟨hK,h.calibration u y hb (fit K hK) hs (hp hK) hn
    (z.prints l hK _ (fun _ => rfl) (fun _ => rfl))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
