module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnetic

/-! Projection on a specified cluster law. The strict inequality
is tested at this law and no moving energy profile is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Local

open Filter Critical.Interaction
open scoped Topology

variable {L : ℕ → Row} {P : FieldLaw 2} {G : ℝ → ℝ} {H A : Dipole}
  {E : FieldLaw 2 → ℝ} {γ C U : ℝ}

theorem projection (h : Reconstruction L P G E H A γ)
    (hc : BoundedTests L G H C) (hC : 0 < C) (hγ : 0 < γ)
    (hm : Initial L G H U) (hl : HasFieldLimit atTop (fun i => (L i).field) P)
    (Q : FieldLaw 2) (hQ : Q ∈ cluster P G) (Δ : ℝ) (hΔ : Scales Q Δ)
    (hgap : E Q + γ < 4*Δ) :
    ∀ (r S z : ℕ → ℝ), Tendsto S atTop atTop → HasFieldLimit atTop (zoom P G ∘ S) Q →
      Shrinks (wallCost L G H) (E Q+γ) r S z →
      ∃ (φ : ℕ → ℕ) (a x : ℝ), StrictMono φ ∧
        Reads (wallCost L G H) (covariance P G H A) (r ∘ φ) (S ∘ φ) (z ∘ φ) (E Q) a x := by
  intro r S z hS hfield hx
  obtain ⟨good,hg,ht⟩ := h Q hQ Δ hΔ r S z hS hfield hx.inner hx.support hx.positive
  obtain ⟨v,hv,hd⟩ := hm.diagonal hl A hS hx hg
  obtain ⟨φ,hφ,he,hm'⟩ := ht v hv hd.large hd.back
  have hp := hφ.tendsto_atTop
  have hb := fun j b hj => hp.eventually (hd.back j b hj)
  obtain ⟨V,_,_,B,x,hr,h₁,h₂,h₀⟩ := hm'.vector (hc.subseq (hd.large.comp hp)) hC hgap
    (hS.comp hp) (fun i => hx.inner (φ i)) (hx.support.comp hp) (fun i => hx.positive (φ i)) hb
  obtain ⟨hu,hw,hz⟩ := hr.read hγ
  rw [hu] at h₁
  rw [hw] at h₂
  refine ⟨φ,B.test B.singlet,B.coefficient x,hφ,B.positive,?_,?_,fun hzero => ?_⟩
  · simpa only [measured,Function.comp_def,one_mul,sub_sub_cancel,sub_zero]
      using h₁.sub (hd.here.comp hp)
  · simpa only [measured,Function.comp_def,sub_sub_cancel,sub_zero]
      using h₂.sub (hd.twice.comp hp)
  have ht' := he.vanish hgap
    (fun i => mul_nonneg (hx.positive _).le ((L (v (φ i))).cost_nonneg ..))
    (fun j i => mul_nonneg (hx.positive _).le ((L (v (φ i))).cost_nonneg ..))
    hb (h₀ (hz hzero))
  simpa only [doubled,Function.comp_def,sub_sub_cancel,sub_zero] using ht'.sub (hd.worst.comp hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Local
end
