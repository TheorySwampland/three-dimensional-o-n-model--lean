module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Slope
import Mathlib.Tactic.Positivity

/-! Combine decay of a scalar moment with an independently measured
late L² tail. Both estimates concern the same output of the actual
block step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Reference MeasureTheory Filter
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment
open Meet.Reading.Orbit renaming weight → layerWeight
open LocalTest (regular)
open scoped ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {p N : ℕ} {s M : ℝ} {x : regular hk}

theorem late_cost (hp : 2 ≤ p) (hs : 0 < s) (hu : s < 1) (hM : 0 ≤ M)
    (hm : 2 * lpNorm x.val (↑(2*p : ℕ)) q.toMeasure ≤ M)
    (ht : ∀ j, N < j → ‖(source hk).slice cubes j x.val‖ ≤ ((j+1:ℝ)*s^j)^p * M)
    (k : ℕ) :
    size hk k p x.val ≤ (layerWeight (k+1) N + ∑' j, layerWeight (k+1) j * s^j) * M := by
  have h (j) := slice_moment hk j (LocalTest.regular_moment x (2*p)) (by omega)
  let d (j : ℕ) := lpNorm ((source hk).slice cubes j x.val) p q.toMeasure
  have h₀ (j) : d j ≤ M := by
    refine le_trans ?_ ((h j).2.trans hm)
    unfold d
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact ENNReal.toReal_mono (h j).1.ne
      (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast (show p ≤ 2*p by omega)))
  have h₁ (j) (hj : N < j) : d j ≤ ((j+1:ℝ)*s^j) * M :=
    dominated hp (h j).1 hM (by positivity) (ht j hj) ((h j).2.trans hm)
  exact le_of_tendsto' (total hk k p hp x).tendsto_sum_nat (weighted hs hu hM h₀ h₁ k)

def Localized (n : ℕ) (x : regular hk) : Prop :=
  (source hk).localize (cubes.box n) x.val = x.val

def SpatialTail (P : Module.End ℝ (regular hk)) : Prop :=
  ∃ (H : ℕ) (r D B : ℝ), 0 < r ∧ r < 1 ∧ 0 ≤ D ∧ 0 ≤ B ∧
    ∀ t n : ℕ, ∀ x : regular hk, Localized n x → ∀ j, cutoff H n < j →
      ‖(source hk).slice cubes j ((P^t) x).val‖ ≤
        D^t * B * ((j+1:ℝ)*r^j) * ‖x.val‖

def Decays (P : Module.End ℝ (regular hk)) (S : Set (regular hk)) : Prop :=
  ∀ p : ℕ, 2 ≤ p → ∃ (a : ℕ) (C ρ : ℝ), 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ t n : ℕ, ∀ x ∈ S, Localized n x →
      lpNorm ((P^t) x).val p q.toMeasure ≤
        C * ρ^t * (layerWeight a n * lpNorm x.val p q.toMeasure)

def Costs (P : Module.End ℝ (regular hk)) (S : Set (regular hk)) : Prop :=
  ∀ k p : ℕ, 2 ≤ p → ∃ (a : ℕ) (c : ℕ → ℝ), Summable c ∧ (∀ t, 0 ≤ c t) ∧
    ∀ t n : ℕ, ∀ x ∈ S, Localized n x →
      size hk k p ((P^t) x).val ≤ c t * (layerWeight a n * lpNorm x.val (↑(2*p : ℕ)) q.toMeasure)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end
