module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Detect

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial

/-! The band assignment is continuous from the right. In a finite
upper band, counting dimensions alone gives a strict spectral gap
above any smaller threshold. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

theorem band_closed_right (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hx : ∀ᶠ d in 𝓝[>] p, x ∈ Band G Δ d) :
    x ∈ Band G Δ p := by
  obtain ⟨d,u,hu,rfl⟩ := hx.exists
  refine ⟨u,⟨hu.agrees,‖u 1‖,?_⟩,rfl⟩
  intro t ht
  have hcont : Continuous (fun q : ℝ => ‖u 1‖ * t^(-q)) :=
    continuous_const.mul (continuous_const.rpow continuous_id.neg (fun _ => Or.inl ht.1.ne'))
  refine ge_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi p)).tendsto ?_
  filter_upwards [hx] with q hq
  obtain ⟨v,hv,he⟩ := hq
  have he' : u t = v t := by
    simpa only [one_smul] using hu.proportional hv hc hb (a := 1) (by rw [one_smul,he]) ht
  rw [he',← he]
  exact hv.sharp hc hb ht

theorem band_gap (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hd : p < d) (hf : FiniteDimensional ℝ (Band G Δ d)) :
    ∃ q : ℝ, p < q ∧ q ≤ d ∧ Band G Δ q = Band G Δ p := by
  classical
  have hex : ∃ k : ℕ, ∃ q : ℝ, p < q ∧ q ≤ d ∧
      Module.finrank ℝ (Band G Δ q) = k := ⟨_,d,hd,le_rfl,rfl⟩
  obtain ⟨q,hpq,hqd,hq⟩ := Nat.find_spec hex
  have : FiniteDimensional ℝ (Band G Δ q) := Submodule.finiteDimensional_of_le (band_mono hqd)
  refine ⟨q,hpq,hqd,le_antisymm (fun v hv => band_closed_right hc hb ?_)
    (band_mono hpq.le)⟩
  have ht : ∀ᶠ t in 𝓝[>] p, t ∈ Set.Ioc p q :=
    Ioc_mem_nhdsGT hpq
  filter_upwards [ht] with t ht
  have he : Band G Δ t = Band G Δ q := by
    refine Submodule.eq_of_le_of_finrank_le (band_mono ht.2) ?_
    rw [hq]
    exact Nat.find_min' hex ⟨t,ht.1,ht.2.trans hqd,rfl⟩
  rw [he]
  exact hv

theorem band_membership_gap (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hd : p < d) (hf : FiniteDimensional ℝ (Band G Δ d)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ d-p ∧ ∀ q : ℝ, q ≤ p+δ → Band G Δ q ≤ Band G Δ p := by
  obtain ⟨q,hpq,hqd,he⟩ := band_gap hc hb hd hf
  refine ⟨q-p,sub_pos.mpr hpq,sub_le_sub_right hqd _,fun t ht => ?_⟩
  rw [← he]
  exact band_mono (by linarith only [ht])

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
