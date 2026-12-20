module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Delayed
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.PacketBound

/-! Uniform local control of the smoothed functions away from the origin.
A positive coordinate supplies both the spectral delay and the time margin
in the packet estimate. Evenness takes care of the opposite half-space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open Filter QFTInfra.Foundation
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse coordinatePacketTransverse_split packetEnergyFourier)

variable {u : ℕ → Point 2 → ℝ} {B : ℝ}

private theorem equicontinuous_at_positive (h : DelayedSpectra u B) (hB : 0 ≤ B)
    {x : Point 2} {i : Fin 3} (hx : 0 < x i) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ y, dist y x < δ → dist (u n y) (u n x) < ε := by
  let d := x i / 3
  have hd : 0 < d := by unfold d; positivity
  have htime : d < x i - d := by unfold d; linarith
  let p (y : Point 2) := WithLp.toLp 2 (fun j : Fin 2 => y (i.succAbove j))
  have hp : Continuous p :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi fun j => continuous_apply (i.succAbove j))
  let a (y : Point 2) := ‖(y i - d) - (x i - d)‖ + ‖p y - p x‖
  let b (y : Point 2) := 3 / d * (B / d) * a y
  have ht : Continuous fun y : Point 2 => y i - d := (continuous_apply i).sub continuous_const
  have hb : Continuous b :=
    continuous_const.mul ((ht.sub continuous_const).norm.add (hp.sub continuous_const).norm)
  have hnear : {y : Point 2 | d < y i - d ∧ b y < ε} ∈ 𝓝 x :=
    ((ht.tendsto x).eventually (lt_mem_nhds htime)).and
      ((hb.tendsto x).eventually (gt_mem_nhds (by simpa [b,a] using hε)))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h i d hd] with n hn
  obtain ⟨σ,hcone,hmass,hσ⟩ := hn
  have hs (w : Point 2) (hw : d ≤ w i - d) :
      packetEnergyFourier σ (w i - d) (p w) = (u n w : ℂ) := by
    have hsplit : (d + (w i - d)) • axis i + coordinatePacketTransverse i (p w) = w := by
      rw [add_sub_cancel]
      exact coordinatePacketTransverse_split i w
    rw [hσ _ (hd.le.trans hw),hsplit]
  intro y hy
  obtain ⟨hy',hby⟩ := hball (Metric.mem_ball.mpr hy)
  have he := norm_packetEnergyFourier_sub_le hd σ hcone hy'.le htime.le (p y) (p x)
  rw [hs y hy'.le,hs x htime.le,← Complex.ofReal_sub,Complex.norm_real] at he
  rw [dist_eq_norm]
  refine (he.trans ?_).trans_lt hby
  exact mul_le_mul (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 3 / d))
    le_rfl (by positivity) (by positivity)

theorem DelayedSpectra.equicontinuous (h : DelayedSpectra u B) (hB : 0 ≤ B)
    (he : ∀ n x, u n (-x) = u n x) :
    ∀ x : Point 2, x ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ y, dist y x < δ → dist (u n y) (u n x) < ε := by
  intro x hx ε hε
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  rcases hi.lt_or_gt with hneg | hpos
  · have hx' : 0 < (-x) i := neg_pos.mpr hneg
    obtain ⟨δ,hδ,hh⟩ := equicontinuous_at_positive h hB hx' ε hε
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hh] with n hn y hy
    have hdist : dist (-y) (-x) < δ := by simpa only [dist_neg_neg] using hy
    simpa only [he] using hn (-y) hdist
  · exact equicontinuous_at_positive h hB hpos ε hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
