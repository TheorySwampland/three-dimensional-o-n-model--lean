module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Split

/-! A small change of ladder table preserves the direction of the
Laurent response on the kernel of the fixed cutoff measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Network.Flow Network.Flow.Slot Filter
open scoped Topology

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t P : H →L[ℝ] H} {f : V →L[ℝ] H} {g : H →L[ℝ] V} {D : V →L[ℝ] V}
    {L ρ α β : ℝ}

def priceBound (T P : H →L[ℝ] H) (f : V →L[ℝ] H) (g : H →L[ℝ] V)
    (D : V →L[ℝ] V) (α β : ℝ) :=
  ‖D‖ * (1 + ‖g‖ * (Split.cost P α β * ‖T.comp (f.comp D)‖))

omit [CompleteSpace H] in
theorem priceBound_nonneg (s : Split (ρ • t) P α β) :
    0 ≤ priceBound (ρ • t) P f g D α β := by
  have := s.cost_nonneg
  unfold priceBound
  positivity

theorem control_past (hc : Flow.Control t f g D L) (hρ : 0 ≤ ρ) (hl : ρ ≤ L)
    (s : Split (ρ • t) P α β) (w : Line V)
    (hz : P (state (ρ • t) f g D w 0) = 0) :
    ‖past w‖ ≤ priceBound (ρ • t) P f g D α β * ‖past (base t f g D ρ w)‖ := by
  let Z := base t f g D ρ
  let X := state (ρ • t) f g D
  let A := (ρ • t).comp (f.comp D)
  have he (n : ℤ) (hn : n ≤ 0) :
      ‖X w n - (ρ • t) (X w (n-1))‖ ≤ ‖A‖ * ‖past (Z w)‖ := by
    rw [show X w n = _ from state_step hc hρ hl w n,add_sub_cancel_left]
    exact A.le_opNorm_of_le (le_past _ (by omega))
  have hx := s.estimate (by positivity) he hz
  refine past_le _ (mul_nonneg (priceBound_nonneg s) (norm_nonneg _)) fun n hn => ?_
  have hu := g.le_opNorm_of_le ((le_past _ hn).trans hx)
  have hv := D.le_opNorm_of_le ((norm_add_le _ _).trans (add_le_add (le_past (Z w) hn) hu))
  rw [recover hc hρ hl w n]
  refine hv.trans_eq ?_
  unfold priceBound A Z
  ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {γ : ℝ}

theorem stable {f : (κ → ℝ) →L[ℝ] H} {g : H →L[ℝ] κ → ℝ} {D : Block κ}
    (hc : Flow.Control t f g D L) (hρ : 0 ≤ ρ) (hl : ρ ≤ L)
    (s : Split (ρ • t) P α β) (hγ : 0 ≤ γ) (hr : γ ≤ F.ratio.val^3)
    (v₀ : ListTable κ) (he : denominator F γ v₀ = base t f g D ρ) :
    ∀ᶠ v in 𝓝 v₀, ∀ w : Line (κ → ℝ),
      (∀ n ≤ (0:ℤ), denominator F γ v w n = 0) →
      P (state (ρ • t) f g D w 0) = 0 → ∀ n ≤ (0:ℤ), w n = 0 := by
  let k := priceBound (ρ • t) P f g D α β
  let Z := denominator F γ
  have ht : Continuous fun v => k * ‖Z v₀ - Z v‖ :=
    continuous_const.mul (continuous_const.sub Z.continuous).norm
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds
    (show k * ‖Z v₀ - Z v₀‖ < 1 by simp))] with v hv
  change k * ‖Z v₀ - Z v‖ < 1 at hv
  intro w hw hz
  apply past_zero
  by_contra! h
  have hu := control_past hc hρ hl s w hz
  rw [← he] at hu
  have hx := hu.trans (mul_le_mul_of_nonneg_left (error F hγ hr v₀ v w hw)
    (priceBound_nonneg s))
  rw [← mul_assoc] at hx
  exact (not_lt_of_ge hx) (mul_lt_of_lt_one_left h hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
