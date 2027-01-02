module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Budget

/-! Choose the observation level after the real height is fixed and then decrease the installation error to meet both bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation.Packet (allowance capacity)
open scoped Topology

variable {m : ℕ} {H : ℝ}

def Scaled (m : ℕ) (H : ℝ) (pay : ℝ → ℝ → Prop) : Prop :=
  ∃ y ≥ (1:ℝ), ∀ A : ℝ, ∀ᶠ j : ℕ in atTop,
    A*y ≤ (width m:ℝ)^j ∧
    ∀ δ > (0:ℝ), ∃ r ∈ Set.Ioo (0:ℝ) δ, pay y r ∧
      ∀ᶠ K : ℝ in 𝓝[>] 0, 0 < K ∧ Translation.Packet.allowance m H*K ≤ 1 ∧
        2*(Translation.Packet.capacity H:ℝ)*
          (Translation.Packet.allowance m H*(K*(width m:ℝ)^j)) ≤ r

theorem scaled (hβ : 1 < (width m:ℝ)) {pay : ℝ → ℝ → Prop}
    (hp : ∃ y ≥ (1:ℝ), ∀ δ > (0:ℝ), ∃ r ∈ Set.Ioo (0:ℝ) δ, pay y r) :
    Scaled m H pay := by
  obtain ⟨y,hy,h⟩ := hp
  refine ⟨y,hy,fun A => ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hβ).eventually
    (eventually_ge_atTop (A*y))] with j hj
  refine ⟨hj,?_⟩
  intro δ hδ
  obtain ⟨r,hr,he⟩ := h δ hδ
  refine ⟨r,hr,he,?_⟩
  have hk : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := hk.const_mul (Translation.Packet.allowance m H)
  have h₂ := ((hk.mul_const ((width m:ℝ)^j)).const_mul
    (Translation.Packet.allowance m H)).const_mul (2*(Translation.Packet.capacity H:ℝ))
  simp only [zero_mul,mul_zero] at h₁ h₂
  filter_upwards [self_mem_nhdsWithin,h₁.eventually_le_const zero_lt_one,
    h₂.eventually_le_const hr.1] with K hK h₁' h₂'
  exact ⟨hK,h₁',h₂'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
