module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Setting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare the squared small parameter with the original moving time scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact

open Filter Asymptotics Reference
open Meet (window PositiveScale)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Residual (slice on_slice)
open scoped Topology Classical

variable {l : Filter ℕ} {y : ℕ → ℝ} {B : ℝ}

def square (y : ℕ → ℝ) (s : ℕ) := y s^2

theorem positive_square (hy : PositiveScale l y) : PositiveScale l (square y) :=
  ⟨hy.pos.mono fun _ hi => pow_pos hi _,by
    change Tendsto (fun s => y s^2) l (𝓝 0)
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hy.zero.pow 2⟩

theorem size (hy : PositiveScale l y) :
    ∀ᶠ s in l, window y s ≤ window (square y) s ∧ window (square y) s ≤ 2*window y s := by
  filter_upwards [hy.large] with s hs
  unfold window at hs ⊢
  unfold square
  rw [Real.log_pow]
  push_cast
  constructor <;> linarith only [hs]

theorem short (hy : PositiveScale l y) :
    window (square y) =O[l] window y := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hy.large,(positive_square hy).large,size hy] with s h h' hs
  rw [Real.norm_of_nonneg (zero_le_one.trans h'),Real.norm_of_nonneg (zero_le_one.trans h)]
  exact hs.2

theorem inside (hy : PositiveScale l y) (hB : 0 < B) : slice l y B ≤ slice l (square y) B := by
  refine le_inf (Residual.time_limit _ _ _).le_comap (le_principal_iff.mpr (on_slice.mpr ?_))
  filter_upwards [size hy] with s hs i hi
  exact hi.trans (mul_le_mul_of_nonneg_left hs.1 hB.le)

theorem outside (hy : PositiveScale l y) (hB : 0 < B) :
    slice l (square y) B ≤ slice l y (2*B) := by
  refine le_inf (Residual.time_limit _ _ _).le_comap (le_principal_iff.mpr (on_slice.mpr ?_))
  filter_upwards [size hy] with s hs i hi
  refine hi.trans ((mul_le_mul_of_nonneg_left hs.2 hB.le).trans_eq ?_)
  rw [← mul_assoc,mul_comm B]

open MeasureTheory
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Overlap (Setting)

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {m : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {δ : ℝ} {q : ℕ × ℤ → Letters A} {S : ℕ → ℕ} {hc : Meet.Mixing.Interior K}

omit [Nonempty A] in
theorem squared (h : Setting ν δ hc β l y q S) : Setting ν δ hc β l (square y) q S := by
  refine ⟨positive_square h.positive,h.respects,?_,?_⟩
  · exact fun hδ _ hB => (h.step hδ _ (mul_pos two_pos hB)).filter_mono (outside h.positive hB)
  intro t ht
  filter_upwards [h.panel (2*t) (by positivity),h.positive.pos] with s hs hp
  rw [square,← Real.rpow_natCast_mul hp.le,mul_neg]
  simpa only [Nat.cast_ofNat] using hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
