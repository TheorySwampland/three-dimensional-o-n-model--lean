module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Transfer

/-! The differential test is confined to nonempty neutral words
at polynomial separation, along a single interval of physical
radii. The selected heat point is measured on the same row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal

open Critical Heat Filter NonGaussian Set
open Reheat (profile)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {u : ℕ → ℕ}
    {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {E : SingleBond} {Δ e κ b : ℝ}

def Tests (he : Insertion h E) (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e) (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (κ : ℝ) : Prop :=
  ∀ N : ℕ, ∀ δ > (0:ℝ), ∃ (j : ℕ) (b : ℝ), 0 < b ∧
    ∀ᶠ s : ℝ in atTop, ∀ hs : Far N s, ∀ x : Table N s, 0 < x.n →
      (∀ i, ‖x.x i‖ ≤ N+2) → Apart x.x s b →
      ∃ (i : Fin (2*x.n)) (z : QFTInfra.Foundation.Point 2), ∃ hz' : ‖z‖ ≤ N+3,
        ∃ w ∈ localClass P κ j s, ∃ L, ∃ M : ℕ,
          let hT := hr.tendsto_T hν hp
          let d := (x.sensor he hs z hz').data hf hν hS hp hT hr hd ht hz
          Nonempty (Trial (d.marking hν hS hp hT ht hg) s (s ^ (min δ 1)) w L) ∧
          Derivative (unmarkedPath x P i) (markedPath x P i) (s ^ (-b))
            (s ^ (min δ 1)) L (s ^ (-(11:ℝ))) M

theorem interval (hb : 0 < b) (m : ℕ) :
    ∀ᶠ s : ℝ in atTop, s ^ (-b) ≤ step (s ^ (-(min b 1 / 2))) m := by
  have he : 0 < b - min b 1 / 2 := by linarith only [hb,min_le_left b 1]
  filter_upwards [eventually_gt_atTop 0,(tendsto_rpow_atTop he).eventually_ge_atTop (2^m)]
    with s hs hm'
  rw [step_eq,le_div_iff₀ (by positivity : (0:ℝ) < 2^m)]
  refine (mul_le_mul_of_nonneg_left hm' (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hs]
  ring_nf

theorem cutoff {a s : ℝ} {N : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N) (ha : a ≤ 1/2) :
    s ^ (-(N:ℝ)) ≤ s ^ (-(min b 1 / 2)) * s ^ (-a) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [← Real.rpow_add (zero_lt_one.trans_le hs)]
  exact Real.rpow_le_rpow_of_exponent_le hs (by linarith only [hn,ha,min_le_right b 1])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal
