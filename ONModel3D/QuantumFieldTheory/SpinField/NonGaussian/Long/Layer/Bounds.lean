module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Layer.Definition

/-! Local control of every prefix inside a long interval. The variation inherited from the most recent short wave retains its clearance factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}

def drift (p : Layer) := error p.δ p.k₀ p.J p.s

theorem Valid.relax (hp : p.Valid) : p.δ + 1/(p.k₀:ℝ)^2 ≤ 1/10000 :=
  hp.small.trans (by norm_num)

theorem Valid.θ_pos (hp : p.Valid) : 0 < p.θ :=
  div_pos hp.positive (Nat.cast_pos.mpr hp.long)

theorem Valid.θ_le (hp : p.Valid) : p.θ ≤ p.δ :=
  div_le_self hp.positive.le (by exact_mod_cast hp.long)

theorem Valid.θ_small (hp : p.Valid) : 12*p.θ ≤ 1/10 := by
  linarith only [hp.θ_le,hp.small,show (0:ℝ) ≤ 1/(p.k₀:ℝ)^2 by positivity]

theorem Valid.θ_sum (hp : p.Valid) (hj : j ≤ p.k) : p.θ * j ≤ p.δ := by
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hp.θ_pos.le).trans_eq ?_
  exact div_mul_cancel₀ _ (Nat.cast_pos.mpr hp.long).ne'

theorem Valid.drift_le (hp : p.Valid) : p.drift ≤ 1/1000000 :=
  (error_bounds hp.positive.le hp.long (le_refl (layers p.k p.s)) p.J p.k₀).2.trans hp.small

theorem Valid.base (hp : p.Valid) (ω : Table) : Variation (p.initial ω) p.s.v
    (variationCost p.δ (1/(p.k₀:ℝ)^2) p.J) := by
  obtain ⟨X,η,N,h⟩ := hp.schedule
  have he := before h hp.short hp.long hp.positive.le (by linarith only [hp.small]) ω
  rw [ite_eq_left hp.kind] at he
  exact he

theorem Valid.gradient_pos (hp : p.Valid) (ω : Table) : 0 < ‖p.gradient ω‖ :=
  (hp.base ω).pos _

theorem Valid.variation (hp : p.Valid) (hj : j ≤ p.k) (ω : Table) :
    Variation (p.level j ω) (p.index j) 1 := by
  have he := hp.base ω
  refine (he.waves (hj.trans hp.le) hp.positive.le (by positivity) hp.θ_pos.le hp.θ_le
    hp.θ_small ω).mono ?_
  refine (cost_anti p.δ (by positivity : 0 ≤ 1/(p.k₀:ℝ)^2)
    (Nat.zero_le (p.J+j))).trans ?_
  rw [variationCost,pow_zero,mul_one]
  linarith only [hp.small]

theorem Valid.control (hp : p.Valid) (hj : j ≤ p.k) (ω : Table)
    (hx : ‖x-p.origin‖ ≤ 31*p.size 0) :
    ‖fderiv ℝ (p.level j ω) x - p.gradient ω‖ ≤ 3100*p.drift*‖p.gradient ω‖ := by
  obtain ⟨X,η,N,h⟩ := hp.schedule
  rw [hp.partial_eq]
  exact partial_gradient h hp.short hp.long hp.positive.le hp.relax
    (hp.layers_eq.symm ▸ hj) ω hx

theorem Valid.slope_le (hp : p.Valid) (hj : j ≤ p.k) (ω : Table)
    (hx : ‖x-p.origin‖ ≤ 31*p.size 0) :
    ‖p.gradient ω‖ ≤ 2*‖fderiv ℝ (p.level j ω) x‖ := by
  obtain ⟨X,η,N,h⟩ := hp.schedule
  rw [hp.partial_eq]
  exact old_le_new h hp.short hp.long hp.positive.le hp.relax
    (hp.layers_eq.symm ▸ hj) ω hx

theorem Valid.lip (hp : p.Valid) (hj : j ≤ p.k) (ω : Table) {y : Space}
    (hx : ‖x-p.origin‖ ≤ 31*p.size 0) (hy : ‖y-p.origin‖ ≤ 31*p.size 0) :
    |p.level j ω x - p.level j ω y| ≤ 2 * ‖p.gradient ω‖ * ‖x-y‖ := by
  obtain ⟨X,η,N,h⟩ := hp.schedule
  rw [hp.partial_eq]
  exact partial_lipschitz h hp.short hp.long hp.positive.le hp.relax
    (hp.layers_eq.symm ▸ hj) ω hx hy

theorem Valid.difference (hp : p.Valid) (hh : h ≤ j) (hj : j ≤ p.k) (ω : Table)
    (hx : ‖x-p.origin‖ ≤ 16*p.size 0) :
    |p.level j ω x - p.level h ω x| ≤ p.size h * ‖p.gradient ω‖ := by
  obtain ⟨X,η,N,hL⟩ := hp.schedule
  rw [hp.partial_eq,hp.partial_eq h]
  refine (intermediate hL hp.short hp.long hp.positive.le hp.relax ω hh
    (hp.layers_eq.symm ▸ hj) hx).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (p.size_pos h).le
    (by linarith only [hp.drift_le] : 24 * p.drift ≤ 1)) (norm_nonneg _)

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
