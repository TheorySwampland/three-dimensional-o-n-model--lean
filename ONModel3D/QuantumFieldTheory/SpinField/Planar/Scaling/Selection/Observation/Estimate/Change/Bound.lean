module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Doubling

/-! # Uniform bounds by varying the report mesh on one wall -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)
open Stress.Fixed.Construction.Mesh.Grid
open Stress.Fixed.Construction.Mesh renaming sample → measured
open scoped Topology

variable {ν : Law} {A C γ c H p α κ t τ σ G δ L₀ : ℝ} {k n : ℕ}
    {W : Window} {Y : Marks}

/-- The local comparisons are used twice per doubling. Both use the
same angular and parity controls, at the larger endpoint 2 n. -/
theorem fixed_step (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hn : 0 < n)
    (ht : 0 < t) (ht' : 2*t ≤ 1) (hℓ : 4 ≤ n*t) (hmin : 2*t^δ ≤ τ)
    (hs : ∀ g : ℕ → ℝ, Adjacent g n (2*n) → g (2*n) = t →
      Nearby (Net.reading W ν Y k) g A δ G τ n (2*n)) :
    let f := atWidth (Net.reading W ν Y k) A n
    total (f t) n ≤ total (f (2*t)) n + (2 * G * 2^27) * t^δ := by
  have hu : t ≤ 1 := by linarith only [ht',ht]
  have hx := width_data hν W Y hk hA ht hu hℓ
  have hy := width_data hν W Y hk hA (by positivity : 0 < 2*t) ht'
    (hℓ.trans (mul_le_mul_of_nonneg_left (by linarith only [ht]) (Nat.cast_nonneg _)))
  exact (hx.total_triangle hy n).trans
    (add_le_add le_rfl (double hν W Y hk hA hn ht ht' hℓ hmin hs))

theorem Uniform.bounded (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (h : Uniform ν (Net.reading W ν Y k) A C γ c H p)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H p) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      total (reading (Net.reading W ν Y k) (reportScale α κ) A n) n ≤ B := by
  obtain ⟨δ,G,τ,M,hδ,hG,hτ,hM,hb⟩ := h
  obtain ⟨σ,hσ,hg⟩ := hr
  have hlim := (Response.Coarse.tendsto_spacing.rpow_const (Or.inr hδ.le)).const_mul 2
  rw [Real.zero_rpow hδ.ne',mul_zero] at hlim
  obtain ⟨a,ha,hend⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (fits hA)
  obtain ⟨b,ha',hmin⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hlim.eventually_le_const hτ)
  let u := min (min τ σ) (min 1 (min a b))
  have hu : 0 < u := lt_min (lt_min hτ hσ) (lt_min one_pos (lt_min ha ha'))
  have hu₁ : u ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have haux : u ≤ min a b := (min_le_right ..).trans (min_le_right ..)
  have he : u ≤ τ := (min_le_left ..).trans (min_le_left ..)
  have he' : u ≤ σ := (min_le_left ..).trans (min_le_right ..)
  refine ⟨endCost (gridCost W k) A (u/2) +
    (2 * G * 2^27) / (2^δ-1) * u^δ,?_⟩
  have hsmall := (reportScale_bound hp.alpha hp.kappa).tendsto_zero.eventually_le_const hu
  filter_upwards [eventually_gt_atTop 0,hp.length.eventually_ge_atTop M,hsmall,
    eventually_forall_ge_atTop.mpr hg] with n hn hℓ hlow hN
  let f := atWidth (Net.reading W ν Y k) A n
  have ht := reportScale_pos α κ n
  have hv (t : ℝ) (ht' : reportScale α κ n ≤ t) : M ≤ n * t :=
    hℓ.trans (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg _))
  rw [reading_width]
  refine doublings (fun t => total (f t) n) ht hlow hδ (by positivity) ?_ ?_
  · intro t hl hh
    have ht' := ht.trans_le hl
    have hu' : t ≤ u := by linarith only [hh,ht']
    have h₈ := hM.trans (hv t hl)
    refine fixed_step hν hk hA hn ht' (hh.trans hu₁) (by linarith only [h₈])
      (hmin ⟨ht',hu'.trans (haux.trans (min_le_right ..))⟩) ?_
    intro g hadj hgt
    have hm : n ≤ 2*n := by omega
    have hmono := decreasing hp.alpha hp.kappa hn hm
    have hroot := hN (2*n) hm n g hadj ((hmono.trans hl).trans_eq hgt.symm)
      (hgt.trans_le (hu'.trans he'))
    refine hb n (2*n) g hadj ?_ (hgt.trans_le (hu'.trans he)) hroot
    rw [length,hgt]
    exact (hv t hl).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) ht'.le)
  intro t hl hmin' ht'
  have ht₀ := ht.trans_le hl
  have h₈ := hM.trans (hv t hl)
  have hroom := hend ⟨ht₀,ht'.trans (haux.trans (min_le_left ..))⟩ n h₈
  exact (end_value hν W Y hk hA hn ht₀ (ht'.trans hu₁) h₈ hroom).trans
    (endCost_mono hA (gridCost_pos _ hk).le (half_pos hu) hmin' (ht'.trans hu₁))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
