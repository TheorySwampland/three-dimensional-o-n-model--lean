module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Tests

/-! The two columns and four-arm exchange recover both readings and
force the doubled free wall to disappear at zero amplitude. The limit
is taken along one mesh for both pairings and the worst doubled wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor

open Critical.Interaction Filter
open scoped Topology

open Magnify (Ready Cutoff)

variable {L : ℕ → Row} {G : ℝ → ℝ} {H A : Dipole} {P Q : FieldLaw 2}
  {η Δ e α a D W C M p K : ℝ} {n : ℕ}

theorem Resolution.detect (h : Resolution L P G H A Q e p)
    (ho : Reheat.Orbit P G η) (hQ : Q ∈ cluster P G) (hΔ : Scales Q Δ)
    (hl : HasFieldLimit atTop (fun i => (L i).field) P) (hH : H.Inside)
    (hr : Radial Q H A Δ e α a 1 D) (hα : 0 < α) (ha : 0 < a)
    (hW : 0 < W) (hm : Initial L G H W)
    (hp : ∀ r, 1 ≤ r → ∀ s, r ≤ s →
      0 ≤ covariance P G H A r s ∧ covariance P G H A r s ≤ W * wallCost L G H r s)
    (hC : 0 < C) (hM : 0 < M) (hc : ∀ᶠ i in atTop, Ready (L i) C M)
    (hK : 1 ≤ K) (hk : Cutoff L P G K n) (hgap : p < 4*Δ) :
    Continuity.Detects P G (wallCost L G H) H A Q e p := by
  intro r S z hS hq hx
  obtain ⟨x,φ,hφ,ht⟩ := select hS hx hW hp
  have hφ' := hφ.tendsto_atTop
  obtain ⟨f,hf,hf'⟩ := h.schedule ho hΔ hl hH hr hα ha hm hC hc hS hq hx
  obtain ⟨g,hg,hg'⟩ := hk Q hQ Δ hΔ S hS hq
  obtain ⟨v,hv,hd⟩ := hm.diagonal hl A hS hx (good := fun i j => f i j ∧ g i j)
    (fun i => (hf i).and (hg i))
  have hy := (hf' v (fun i => (hv i).1)).comp hφ'
  have hw := signal hd hφ' ht
  refine ⟨φ,1,x,hφ,zero_lt_one,by simpa only [mul_one,Function.comp_apply] using ht,?_,fun hz => ?_⟩
  · simpa only [measured,mul_one,Function.comp_def,sub_sub_cancel,sub_zero]
      using (hy.double ha hw).sub (hd.twice.comp hφ')
  have hr' := (hg' v (fun i => (hv i).2) hd.large).comp hφ'
  have hb := fun j b hj => hφ'.eventually (hd.back j b hj)
  have hz' (i) := hx.positive (φ i)
  have hδ := (ho.cluster_strict hQ).2.dimension (ho.power hQ hΔ)
  have he := hr'.exchange (p := p) (G := G) hK (by linarith only [hδ.1])
    ((hd.large.comp hφ').eventually hc) hC hM hH (hS.comp hφ') (fun i => hx.inner (φ i))
    (hx.support.comp hφ') hz' hb
  have hu := he.vanish hgap
    (fun i => mul_nonneg (hz' i).le ((L (v (φ i))).cost_nonneg ..))
    (fun j i => mul_nonneg (hz' i).le ((L (v (φ i))).cost_nonneg ..))
    hb (hy.outer_zero ha hz' (hz ▸ hw))
  simpa only [doubled,Function.comp_def,sub_sub_cancel,sub_zero] using hu.sub (hd.worst.comp hφ')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor
end
