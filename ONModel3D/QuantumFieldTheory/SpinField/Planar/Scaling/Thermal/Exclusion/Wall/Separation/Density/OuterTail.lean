module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Tilt

/-! Domination on small angular events controls the large predictions
of a translated positive pair, including its total mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Threshold (reflected free_at_chi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed (IsBoundedObservable)

variable {A Z : Reading} {D : Set Site} {M : ℝ}

variable {ι : Type*} {l : Filter ι} {H : ι → Set Site} {V : ι → Reading}

theorem bounded_mass (hd : Dominates l H (fun _ => vacuum) (fun i => tilt (V i)))
    (hm : ∀ i, Measurable (V i)) (hz : ∀ i σ, 0 ≤ V i σ) :
    ∃ B > (0:ℝ), ∀ᶠ i in l, (∫ σ, V i σ ∂vacuum) < B := by
  obtain ⟨δ,hδ,ha⟩ := hd 1 zero_lt_one
  let c := min 1 (δ/2)
  have hc : 0 < c := lt_min zero_lt_one (half_pos hδ)
  have hv : Valid (fun _ => c) := ⟨measurable_const,fun _ => ⟨hc.le,min_le_left ..⟩⟩
  have h₀ : (∫ _ : Spin, c ∂vacuum) < δ := by
    rw [integral_const,probReal_univ,one_smul]
    exact lt_of_le_of_lt (min_le_right ..) (half_lt_self hδ)
  refine ⟨1/c,by positivity,?_⟩
  filter_upwards [ha] with i hi
  have hh := hi _ hv (fun _ _ _ => rfl) h₀
  rw [tilted (hm i) (hz i),integral_mul_const] at hh
  exact (lt_div_iff₀ hc).mpr hh

theorem uniform_tail (hd : Dominates l H (fun _ => vacuum) (fun i => tilt (V i)))
    (hm : ∀ i, Measurable (V i)) (hi : ∀ i, Integrable (V i) vacuum)
    (hz : ∀ i σ, 0 ≤ V i σ) (ε : ℝ) (he : 0 < ε) :
    ∃ M ≥ (0:ℝ), ∀ᶠ i in l, (∫ σ, (|predictOld (H i) (V i) σ| - M)⁺ ∂vacuum) < ε := by
  obtain ⟨B,hB,hu⟩ := bounded_mass hd hm hz
  obtain ⟨δ,hδ,ha⟩ := hd ε he
  have hM := div_pos hB hδ
  refine ⟨B/δ,hM.le,?_⟩
  filter_upwards [hu,ha] with i h₁ h₂
  obtain ⟨A,hv,hs,h₃,h₄⟩ := large_prediction (H i) (hm i) (hi i) (hz i) hM.le
  refine h₄.trans_lt (h₂ _ hv hs ?_)
  exact lt_of_mul_lt_mul_left ((h₃.trans_lt h₁).trans_eq
    (div_mul_cancel₀ B hδ.ne').symm) hM.le

theorem cluster_nonneg (k : Fin 3) (P : Pair) (s t : ℕ) (σ : Spin) :
    0 ≤ cluster k P s t σ :=
  mul_nonneg (P.far_nonneg _) (P.near_nonneg _)

theorem tails_of_dominates {j : ι → ℕ} {K : ℕ → Finset Site} {k : Fin 3} {P : ι → Pair}
    {b : ι → ℕ} (hd : ∀ s z : ι → ℕ, (∀ᶠ a in l, |(s a:ℤ)-z a| ≤ b a) →
      Dominates l (fun a => (rim (K (j a)) : Set Site)) (fun _ => vacuum)
        (fun a => tilt (cluster k (P a) (s a) (z a)))) :
    Tails l j K k P b := fun s z hs =>
  uniform_tail (hd s z hs) (fun _ => (bounded_cluster ..).1)
    (fun _ => (bounded_cluster ..).integrable (freeState betaChi)) (fun _ _ => cluster_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
