module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Probe

/-! The Ward response fixes a positive lower bound on the magnetic radial
shear at every width in the unit ball. The comparison stress need not
itself be obtained by taking the six-pair limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Fixed Geometry ScalarStressKernel Insertion.Radial
open scoped Topology

namespace Shear

variable {G : ScalarStressKernel 2 (Fin 2)} {P : Four} {Δ B h : ℝ}

/-- Reflection measurement of the stress at a separation of one, with
the shear label of squared norm 1/2 on both ends. -/
def probeNorm (G : ScalarStressKernel 2 (Fin 2)) : ℝ :=
  2 * reflectedPairing G probe probe

theorem square_nonneg (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hh : 0 < h) (h1 : h < 1) : 0 ≤ shearSquare P Δ h := by
  have he : 0 ≤ product G Δ (packet hh h1) (packetWeight Δ h) (packet hh h1) (packetWeight Δ h) :=
    pairing_nonneg hc _ _
  rw [packet_square hm] at he
  exact nonneg_of_mul_nonneg_right he (by norm_num)

/-- The constant on the left is the square of the magnetic Ward charge.
There is no use of point splitting, even at a single width. -/
theorem probe_lower (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (ht : HasStressThreePoint G Δ) (hh : 0 < h) (h1 : h < 1) :
    (-(3 * Δ) / (8 * Real.pi)) ^ 2 ≤ probeNorm G * shearSquare P Δ h := by
  have he := chart_cauchy hc (packet hh h1) (packetWeight Δ h) probe
  rw [probe_response ht, packet_square hm] at he
  exact he.trans_eq (by rw [probeNorm]; ring)

private theorem charge_pos (hΔ : 0 < Δ) : 0 < (-(3 * Δ) / (8 * Real.pi)) ^ 2 :=
  sq_pos_of_ne_zero (div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity))

theorem probeNorm_pos (hΔ : 0 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (ht : HasStressThreePoint G Δ) : 0 < probeNorm G := by
  have hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = spin G 4 l x := fun _ _ _ => rfl
  have hh : (1 / 2 : ℝ) < 1 := by norm_num
  exact pos_of_mul_pos_left (lt_of_lt_of_le (charge_pos hΔ)
    (probe_lower hc hm ht one_half_pos hh)) (square_nonneg hc hm one_half_pos hh)

/-- The bound uses the norm of any stress with the standard mixed
three-point response to this same magnetic fourth moment. -/
theorem uniform_lower (hΔ : 0 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (ht : HasStressThreePoint G Δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r < 1 → c ≤ shearSquare P Δ r := by
  have hp := probeNorm_pos hΔ hc ht
  refine ⟨(-(3 * Δ) / (8 * Real.pi)) ^ 2 / probeNorm G, div_pos (charge_pos hΔ) hp, ?_⟩
  intro r hr hr'
  rw [div_le_iff₀ hp, mul_comm (shearSquare P Δ r)]
  exact probe_lower hc hm ht hr hr'

theorem limit_positive (hΔ : 0 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (ht : HasStressThreePoint G Δ)
    (hl : Tendsto (shearSquare P Δ) (𝓝[>] 0) (𝓝 B)) : 0 < B := by
  obtain ⟨c, hp, he⟩ := uniform_lower hΔ hc hm ht
  refine hp.trans_le (ge_of_tendsto hl ?_)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with r hr hr' using he r hr hr'

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
