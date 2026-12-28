module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse

/-! One clipping level controls the continuum error and the
error on every integer sequence realizing the same law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable (X : Pulse) (hQ : HasProducts Q)

def Close (n : ℕ) (ε : ℝ) : Prop :=
  ‖X.value hQ - probe Q (X.trim n)‖ < ε ∧
  ∀ (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest)
    (u : ℕ → ℕ) (hu : ∀ i, 0 < u i),
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) Q →
      ∀ᶠ i in atTop,
        ‖vector ν (X.actual ν hS f (reciprocal (u i) (hu i))) -
          read ν hS f (reciprocal (u i) (hu i)) (X.trim n)‖ < ε

theorem cut (he : 0 < ε) : ∃ n, X.Close hQ n ε := by
  let δ := ε / (|X.gain|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hall {x : ℝ} (hx : 0 ≤ x) (h : x^2 < δ^2) : |X.gain| * x < ε := by
    have ht : x < δ := lt_of_pow_lt_pow_left₀ 2 hδ.le h
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx).trans_lt
      ((lt_div_iff₀' (by positivity : 0 < |X.gain|+1)).mp ht)
  have hh := (tendsto_const_nhds (x := ‖dipole X.pair hQ‖^2)).sub (tendsto_clip_sq X.pair hQ)
  rw [sub_self] at hh
  obtain ⟨n,hn⟩ := (hh.eventually_lt_const (sq_pos_of_pos hδ)).exists
  refine ⟨n,?_,?_⟩
  · rw [X.trim_error]
    exact hall (norm_nonneg _) ((dipole_error X.pair hQ n).trans_lt hn)
  intro ν S hS f u hu hl
  have ht := (tendsto_pair_sq hS X.pair hl).sub (tendsto_read_sq ν hS f hl.1 (clip X.pair n))
  filter_upwards [ht.eventually_lt_const hn] with i hi
  rw [X.actual_error]
  exact hall (norm_nonneg _) ((pair_error ν hS f X.pair _ n).trans_lt hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse
end
