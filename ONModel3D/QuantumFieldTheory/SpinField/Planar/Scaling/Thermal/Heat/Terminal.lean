module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Lift

/-! The fixed-order hypotheses on a separated local configuration.
Every datum is either an initial value, a short-distance recurrence,
or a heat-window approximation before integration of the derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Filter Set
open Heat.Dyadic
open scoped Topology

/-- Endpoint paths for the two measured columns. The roots include the
ones needed by either column. The factors `scale j` convert to a common
normalization at the contracted configurations. -/
structure Contraction (v L B E : ℝ) where
  roots : List ℝ
  stable : Stable roots
  q : ℝ
  ratio : q < 1
  H : ℝ
  error : H / (1-q) ≤ E/2
  Z : ℝ
  x : ℕ → ℝ
  y : ℕ → ℝ
  first : Tendsto x atTop (𝓝 Z)
  second : Tendsto y atTop (𝓝 Z)
  residual : Remainder roots x H q
  markedResidual : Remainder roots y H q
  U : Fin (roots.length+1) → ℝ → ℝ
  A : Fin (roots.length+1) → ℝ → ℝ
  scale : Fin (roots.length+1) → ℝ
  unmarked : ∀ j, x j.val = scale j * U j 1
  marked : ∀ j, y j.val = scale j * A j 1
  size : ∃ R ≥ (0 : ℝ), (∀ i ≤ roots.length, |x i| ≤ R) ∧ price roots * R ≤ B
  lower : 2 ≤ B * |Z|
  initial : ℝ
  start : ∀ j, (A j 0 - U j 0) / U j 0 = initial
  weight : |v| ≤ B * |initial| + E
  bound : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, 1 ≤ B * U j u ^ 2
  order : ℕ
  derivative : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∃ d e c X Y P R,
    HasDerivWithinAt (U j) d (Icc 0 1) u ∧ HasDerivWithinAt (A j) e (Icc 0 1) u ∧
    Jet order c X Y (U j u) (A j u) d e P R B L E

variable {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)} {t : ℝ} {ℓ : ℕ → ℕ}

/-- Supply the finite-order transfer at any positive loss, capping the
loss used in the intermediate denominator estimates at one. -/
theorem Contraction.transfer {m : Marking ν t ℓ} {S δ v L w : ℝ}
    (h : Contraction v L (S ^ (min δ 1)) (S ^ (-(11 : ℝ))))
    (d : Trial m S (S ^ (min δ 1)) w L) (hS : 1 ≤ S) :
    Transfer v m.value w (S ^ δ) (S ^ (-(11 : ℝ))) := by
  obtain ⟨R, hR, hx, hr⟩ := h.size
  obtain ⟨c, _, hc⟩ := common h.stable h.ratio h.error h.first h.second
    h.residual h.markedResidual h.unmarked h.marked hR hx hr h.lower
  have hp := zero_lt_one.trans_le hS
  have hsm : S ^ (min δ 1) * S ^ (-(11 : ℝ)) ≤ 1 := by
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hS
      (by linarith only [min_le_right δ 1])
  have ht := transfer_of_common hc (d.quadratic hS) (by positivity)
    (by positivity) hsm h.start h.bound h.derivative h.weight
  have hle := Real.rpow_le_rpow_of_exponent_le hS (min_le_left δ 1)
  exact ht.lift (K := 1) (N := 0) (by positivity) (by positivity)
    hle le_rfl zero_le_one (by simpa using hle) (by simp) (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
