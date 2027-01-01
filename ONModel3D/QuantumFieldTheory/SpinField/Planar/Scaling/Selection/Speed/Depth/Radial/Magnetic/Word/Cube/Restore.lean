module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Reading

/-! The calibrated point word and all terminal second moments are
controlled by the individual free-cube estimates and the real
joint ring separation. All reference probabilities remain local. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube

open MeasureTheory NonGaussian Finset Reference
open Stress.Fixed Stress.Fixed.Construction
open Meet.Marker (Second word rest)
open Meet.Mixing (mean)
open Meet.Calibration (normalized)
open Survey (Index Record Fibers panel sites observedAt)
open Real
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {a : ℕ} {K : Channel a A} {Y : Signal.Mark → ℕ × Finset Site}
    {w : List Signal.Mark} {m : Fin 2 → A → ℝ}
    {p : Letters A} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ρ : Ω → SpinConfiguration 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {s : Index w → ℕ} {x : Index w → Site} {F G : Index w → Observable}
    {o : Ω → Survey.Record Y w A} {u : Index w → ℝ} {f : Index w → Ω → ℝ}
    {O : Index w → MeasurableSpace Ω}
    {J : ℕ} {d κ θ B C c δ : ℝ}

set_option maxHeartbeats 650000 in
theorem restore (hν : IsFreeBoundaryState betaChi ν) (h : Cost ν C)
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hp : MeasurePreserving ρ μ ν.toMeasure)
    (hc : Clear s x) (hv : Fibers K Y m w p μ o f u d)
    (hu : ∀ i, 0 < u i) (ht : ∀ i, (√(u i))⁻¹ ≤ exp (κ*J)) (hk : 0 ≤ κ)
    (hr : Meet.Marker.Ring μ (observedAt Y w o) O f 1 δ)
    (hd : 0 ≤ c) (hl : w.length ≤ J)
    (hj : 1 ≤ (J:ℝ)) (hδ : δ ≤ exp (-2*θ*(J:ℝ)^3)) (hj' : 2*κ+c+1 ≤ θ*J)
    (hn : normalized u f = fun i => shifted x F i ∘ ρ) (hG : Supported s G)
    (hf : ∀ i, Good (s i) (F i - wall s G i) (B*exp (-c*J)))
    (hg : ∀ i, Good (s i) (wall s G i) B) :
    let T := panel K Y m w
    T.Positive (mean p T.sites) ∧ T.Restores (mean p T.sites)
      (∫ σ, Meet.Marker.word univ (shifted x G) σ ∂ν.toMeasure) J (C*(2*B)) (C*B) c := by
  have he := mul_le_of_le_one_right (zero_le_one.trans hB) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (Nat.cast_nonneg J)))
  have hh := h.correct hp hc (mul_nonneg (zero_le_one.trans hB) (exp_pos _).le) he hn hf hg
  have ha : 1 ≤ C*(2*B) := one_le_mul_of_one_le_of_one_le hC (by linarith)
  rw [← hc.original hG hν hp]
  exact hv.physical hu ht hk hr ha (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hC hB))
    hd hl hj hδ hj' (by rw [mul_assoc]; exact hh.1) hh.2.1 hh.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube
end
