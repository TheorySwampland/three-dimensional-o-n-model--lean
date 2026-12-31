module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Sustain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Result
import Mathlib.Tactic.Positivity

/-! Pass the spatial constraints from every finite iterate
to the real infinite trajectory coordinate by coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable {d : Data E U} {init : U → E} {step : ℕ → E → E} {mask : ℕ → Bool}
    {x y z : State E U} {ρ θ ε δ : ℝ}

variable {P : AddSubgroup E} {Q : AddSubgroup U}

namespace Sustains

omit [NormedSpace ℝ E] in
theorem limit {f : ℕ → E} {u : ℕ → ℝ} {z : E}
    (hP : IsClosed (P : Set E)) (hf : ∀ i, f i ∈ P)
    (hb : ∀ i, ‖f i - z‖ ≤ u i) (ht : Tendsto u atTop (𝓝 0)) : z ∈ P :=
  hP.mem_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) hb ht)) (.of_forall hf)

theorem result (h : Sustains d P Q)
    (hi : ∀ y ∈ Q, init y ∈ P) (hl : ∀ j, ∀ x ∈ P, step j x ∈ P)
    (hP : IsClosed (P : Set E)) (hQ : IsClosed (Q : Set U))
    (hx : Solution d init step mask ρ θ a x) : Fits P Q x := by
  have hf := h.iter hi hl mask
  refine ⟨limit hQ (fun i => (hf i).start) (fun i => (hx.error i).start) (halves a),?_,?_⟩
  · intro j
    refine limit hQ (fun i => (hf i).low j) (fun i => (hx.error i).low j) ?_
    simpa only [zero_mul,mul_zero] using ((halves a).mul_const (θ^j)).const_mul ρ
  intro j
  refine limit hP (fun i => (hf i).high j) (fun i => (hx.error i).high j) ?_
  simpa only [zero_mul] using (halves a).mul_const (θ^j)

variable [CompleteSpace E] [CompleteSpace U]
    {L : ℝ} {curve : ℝ → Data E U} {start : ℝ → U → E} {advance : ℝ → ℕ → E → E}

theorem solve (hs : Budget M C b D γ) (h : Input C b D γ L curve start advance)
    (hd : ∀ t, Sustains (curve t) P Q) (hP : IsClosed (P : Set E)) (hQ : IsClosed (Q : Set U))
    (hi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ Q, start t y ∈ P)
    (hl : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, ∀ x ∈ P, advance t j x ∈ P) :
    ∃ K > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∃ (v : U) (B : ℕ → E),
      ‖v‖ ≤ K*‖t‖ ∧ (∀ j, ‖B j‖ ≤ K*‖t‖*rate b D γ^j) ∧
        Background (start t) (advance t) v B ∧ v ∈ Q ∧ ∀ j, B j ∈ P := by
  have hp := price_pos C h.positive
  obtain ⟨r,_,hr⟩ := h.trials hs
  refine ⟨2*price C L,by positivity,?_⟩
  filter_upwards [hr,hi,hl] with t ht h₀ h₁
  obtain ⟨x,hx⟩ := ht.solve full
  have hm := (hd t).result h₀ h₁ hP hQ hx
  obtain ⟨hv,hB,hb⟩ := ht.result hx
  simp only [mul_assoc] at hB ⊢
  exact ⟨_,_,hv.trans (le_mul_of_one_le_left (by positivity) one_le_two),hB,hb,
    hm.start,(hd t).field hm⟩

end Sustains


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
