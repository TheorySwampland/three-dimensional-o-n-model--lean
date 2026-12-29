module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor.Retain

/-! Choose the reference depth for each angular accuracy and pass
all of these estimates to the same mesh sequence as the free walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor

open Critical.Interaction Filter
open scoped Topology

open Magnify (Ready)

variable {L : ℕ → Row} {G : ℝ → ℝ} {H A : Dipole} {P Q : FieldLaw 2}
  {S r z : ℕ → ℝ} {η Δ e α a D W C M p : ℝ}

theorem Resolution.schedule (h : Resolution L P G H A Q e p)
    (ho : Reheat.Orbit P G η) (hΔ : Scales Q Δ)
    (hl : HasFieldLimit atTop (fun i => (L i).field) P) (hH : H.Inside)
    (hr : Radial Q H A Δ e α a 1 D) (hα : 0 < α) (ha : 0 < a)
    (hm : Initial L G H W) (hC : 0 < C) (hc : ∀ᶠ i in atTop, Ready (L i) C M)
    (hS : Tendsto S atTop atTop) (hq : HasFieldLimit atTop (zoom P G ∘ S) Q)
    (hx : Shrinks (wallCost L G H) p r S z) :
    ∃ good : ℕ → ℕ → Prop, (∀ i, ∀ᶠ n in atTop, good i n) ∧
      ∀ v : ℕ → ℕ, (∀ i, good i (v i)) → Control (L ∘ v) G H A r S z e a := by
  apply retain
  intro j δ hδ
  let ε := min δ (a/2)
  have he : 0 < ε := lt_min hδ (half_pos ha)
  obtain ⟨k,hk,hk'⟩ := ((h r S z hS hq hx j ε he).and
    (reference ho hS hq hΔ hl hr hα j he)).exists
  refine ⟨Mode.power e k * (C * (C*W)),?_⟩
  filter_upwards [hk,hk',Magnify.small_radius hS hx.inner hx.support (j+k)] with i hi hf hu
  filter_upwards [hi,hf,hc,hm.eventually_cost (hu.1.trans hu.2) le_rfl]
    with n hn hn' hc' hw
  have hb := estimate hn hn' hc' hC hH hu.1 hu.2 (hx.positive i) ha (min_le_right ..) hw
  rw [Mode.mul_radius] at hb
  have hle : ε ≤ δ := min_le_left ..
  exact ⟨hb.step.trans (mul_le_mul_of_nonneg_right hle (by positivity)),
    hb.outer.trans (add_le_add le_rfl hle)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor
end
