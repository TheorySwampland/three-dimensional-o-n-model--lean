module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Template

/-! The separated Ward tests for both cubic components are evaluated on the
same subsequence. A curl supported away from the two magnetic probes measures
the difference of the coefficients. A relative translation measures their common value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Filter
open scoped Topology

variable {ι : Type*} {A : ι → Part → ℝ} {c w : Part → ℕ → ℝ}

/-- Two independent readings of the Ward functional. -/
structure Detects (A : ι → Part → ℝ) : Prop where
  curl : ∃ u, A u .diagonal ≠ 0 ∧ A u .diagonal + A u .shear = 0
  translation : ∃ v, A v .diagonal + A v .shear ≠ 0

/-- Equality of the limiting response with the standard Ward normalization. -/
def Balances (A : ι → Part → ℝ) (d f : ℝ) : Prop :=
  ∀ u, (d - 1) * A u .diagonal + (f - 1) * A u .shear = 0

theorem Detects.unique (h : Detects A) {d f : ℝ} (he : Balances A d f) :
    d = 1 ∧ f = 1 := by
  obtain ⟨u, hu, hu'⟩ := h.curl
  obtain ⟨v, hv⟩ := h.translation
  have hdf : d = f := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (d - f) * A u .diagonal = 0 from ?_)).resolve_right hu
    linear_combination he u - (f - 1) * hu'
  subst f
  have hd : d = 1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (d - 1) * (A v .diagonal + A v .shear) = 0
      from ?_)).resolve_right hv
    rw [mul_add, he v]
  exact ⟨hd, hd⟩

/-- The two components are tested after passing to a common subsequence. -/
def ClusterWard (A : ι → Part → ℝ) (c w : Part → ℕ → ℝ) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ d f : ℝ,
    Tendsto (fun k => c .diagonal (φ k) * w .diagonal (φ k)) atTop (𝓝 d) →
    Tendsto (fun k => c .shear (φ k) * w .shear (φ k)) atTop (𝓝 f) →
    Balances A d f

/-- Construct the comparison of coefficients directly from one family of
lattice readings. The first limit is the true Ward response. The second
limit is the replacement of both components by reference observables. -/
theorem clusterWard_of_tendsto {L : ℕ → ι → ℝ}
    (hward : ∀ u, Tendsto (fun n => L n u) atTop (𝓝 (A u .diagonal + A u .shear)))
    (href : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ d f : ℝ,
      Tendsto (fun k => c .diagonal (φ k) * w .diagonal (φ k)) atTop (𝓝 d) →
      Tendsto (fun k => c .shear (φ k) * w .shear (φ k)) atTop (𝓝 f) →
      ∀ u, Tendsto (fun k => L (φ k) u) atTop (𝓝 (d * A u .diagonal + f * A u .shear))) :
    ClusterWard A c w := by
  intro φ hφ d f hd hf u
  have he := tendsto_nhds_unique (href φ hφ d f hd hf u) ((hward u).comp hφ.tendsto_atTop)
  linear_combination he

/-- Equations (3) and (5) of the constant calibration imply (6) on the
whole sequence. The boundedness constants may differ between the two types. -/
theorem Detects.tendsto (h : Detects A)
    (hb : ∀ p, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |c p n * w p n| ≤ C)
    (hc : ClusterWard A c w) (p : Part) :
    Tendsto (fun n => c p n * w p n) atTop (𝓝 1) := by
  let x (n : ℕ) := (c .diagonal n * w .diagonal n, c .shear n * w .shear n)
  obtain ⟨D, _, hD⟩ := hb .diagonal
  obtain ⟨F, _, hF⟩ := hb .shear
  have hm : ∀ᶠ n in atTop, x n ∈ (Set.Icc (-D) D ×ˢ Set.Icc (-F) F) := by
    filter_upwards [hD, hF] with n hn hn' using ⟨abs_le.mp hn, abs_le.mp hn'⟩
  have ht : Tendsto x atTop (𝓝 (1, 1)) := by
    refine (isCompact_Icc.prod isCompact_Icc).tendsto_nhds_of_unique_mapClusterPt hm ?_
    intro b _ hcl
    obtain ⟨φ, hφ, hφb⟩ := hcl.tendsto_subseq
    obtain ⟨hd, hf⟩ := h.unique (hc φ hφ b.1 b.2 hφb.fst_nhds hφb.snd_nhds)
    exact Prod.ext hd hf
  cases p with
  | diagonal => exact ht.fst_nhds
  | shear => exact ht.snd_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
