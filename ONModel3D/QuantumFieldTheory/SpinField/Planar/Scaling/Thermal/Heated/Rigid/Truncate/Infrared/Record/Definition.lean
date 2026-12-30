module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Pair

/-! The normalized reading of a remote dipole at a record radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (Row gibbsAverage)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {u : ℕ → ℕ} {β : ℕ → ℝ} {l : ℕ → Observable → ℝ}

def response (ν : Collision.State) (a b : Site) (N : ℝ) (X : Observable) : ℝ :=
  outer ν (dipole a b) X / N

def shiftedRead (f : Observable → ℝ) (z : Site) (X : Observable) : ℝ := f (X ∘ moveSpin z)

/-- At all centers and all fixed fractions of the observation scale, the same power applies. -/
structure Regularity (u : ℕ → ℕ) (β : ℕ → ℝ) (l : ℕ → Observable → ℝ) : Prop where
  reader : ∀ k : ℕ, 1 ≤ k → ∀ᶠ i in atTop, Reader (β i) (k*u i) (l i)
  bound : ∃ C > (0:ℝ), ∀ k : ℕ, 1 ≤ k → ∀ δ > (0:ℝ), ∀ᶠ i in atTop,
    ∀ z ∈ box (k*u i), ∀ s : ℕ, δ * u i ≤ s → s ≤ k*u i →
      Strong (β i) 128 (shiftedRead (l i) z) s (C * ((s:ℝ)/u i)^(95/32:ℝ))

/-- Fixing a center retains all smaller and larger constant radii. -/
structure AtCentre (u : ℕ → ℕ) (β : ℕ → ℝ) (l : ℕ → Observable → ℝ) : Prop where
  reader : ∀ᶠ i in atTop, Reader (β i) (2*u i) (l i)
  bound : ∃ C > (0:ℝ), ∀ k : ℕ, 2 ≤ k → ∀ δ > (0:ℝ), ∀ᶠ i in atTop,
    ∀ s : ℕ, δ * u i ≤ s → s ≤ k*u i →
      Strong (β i) 128 (l i) s (C * ((s:ℝ)/u i)^(95/32:ℝ))

theorem AtCentre.power (h : AtCentre u β l) (hu : ∀ i, 0 < u i) :
    Ground.Power u β l (95/32:ℝ) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨C,hC,fun k hk => ?_⟩
  filter_upwards [hb k hk 1 zero_lt_one] with i hi
  have hku : (u i:ℝ) ≤ (k*u i:ℕ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega))
  have ht := hi (k*u i) (by rwa [one_mul]) le_rfl
  rwa [Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (hu i) : (0:ℝ) < u i).ne'] at ht

theorem Regularity.centre (h : Regularity u β l) : AtCentre u β l := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨h.reader 2 one_le_two, C,hC,fun k hk δ hδ => ?_⟩
  filter_upwards [hb k (by omega) δ hδ] with i hi
  have he : shiftedRead (l i) 0 = l i := by
    funext X
    have hz : moveSpin 0 = (id : SpinConfiguration 2 → SpinConfiguration 2) := by
      funext σ x
      simp [moveSpin]
    rw [shiftedRead,hz,Function.comp_id]
  have hx := hi 0 (mem_box_norm.mpr (by rw [norm_zero]; positivity))
  rwa [he] at hx

theorem Regularity.reindex (h : Regularity u β l) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) :
    Regularity (u ∘ v) (β ∘ v) (l ∘ v) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  exact ⟨fun k hk => hv.eventually (h.reader k hk),C,hC,
    fun k hk δ hδ => hv.eventually (hb k hk δ hδ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR
end
