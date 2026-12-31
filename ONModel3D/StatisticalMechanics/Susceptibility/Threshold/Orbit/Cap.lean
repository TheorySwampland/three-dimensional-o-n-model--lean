module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Seed
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Insertion.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact

/-! Uniform second moments for the cubically averaged observable.
Compactness is used at a single magnetic window. Convergence to a
specific common law over all spacings is unnecessary. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter MeasureTheory Synchronous
open QuantumFieldTheory.SpinField Critical Critical.Interaction Planar.Scaling Thermal
open NonGaussian (betaChi)
open Bond (State)
open Bond.Single.Outer (seed)
open Infrared (sample Cubic Dipole)
open Projection (vec)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest}

private theorem centered_cap (ν : State) (X : Reading) :
    ‖vec ν (Infrared.center ν X)‖ ≤ ‖vec ν X‖ := by
  have he : Infrared.center ν X = X - E ν X • (1 : Reading) := by
    ext σ
    simp only [Infrared.center,E_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
      ContinuousMap.const_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    Projection.inner_vec,Projection.inner_vec,he]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    map_sub,map_smul,smul_eq_mul,E_one]
  linarith only [sq_nonneg (E ν X)]

theorem pair_cap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (H : Dipole) :
    ∃ C > (0:ℝ), ∀ {s : ℕ} (hs : 0 < s),
      ‖vec ν (sample hS (probeUnit ν S f) (reciprocal s hs) H)‖ ≤ C := by
  let F (s : ℕ) := ‖Bond.pair ν hS f H (reciprocal (s+1) (Nat.succ_pos _))‖
  suffices ∃ C > (0:ℝ), ∀ n, F n ≤ C by
    obtain ⟨C,hC,h⟩ := this
    refine ⟨C,hC,?_⟩
    rintro (_|s) hs
    · exact (lt_irrefl _ hs).elim
    exact h s
  by_contra! h
  choose n hn using fun i : ℕ => h ((i:ℝ)+1) (by positivity)
  have hl : Tendsto (F ∘ n) atTop atTop :=
    tendsto_atTop_mono (fun i => (lt_add_one _).le.trans (hn i).le) tendsto_natCast_atTop_atTop
  let u i := n i + 1
  have hu : Tendsto u atTop atTop := by
    refine tendsto_atTop.mpr fun l => ?_
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.Iic l) F
      ⟨l,Finset.mem_Iic.mpr le_rfl⟩
    filter_upwards [hl.eventually (eventually_gt_atTop (F j))] with i hi
    exact le_of_not_gt fun he => hi.not_ge (hj _ (Finset.mem_Iic.mpr (by unfold u at he;omega)))
  have hp (i) : 0 < u i := Nat.succ_pos _
  have hr : Vanishing (fun i => reciprocal (u i) (hp i)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hu)
  obtain ⟨k,Q,hk,hQ,_,_⟩ := probe_extract hν hS hf hr
  have ht := (Bond.tendsto_pair_sq (u := u ∘ k) (hup := fun i => hp (k i)) hS H hQ).sqrt
  simp only [Real.sqrt_sq (norm_nonneg _)] at ht
  exact not_tendsto_nhds_of_tendsto_atTop (hl.comp hk.tendsto_atTop) _ ht

theorem window_cap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) :
    ∃ C > (0:ℝ), ∀ {s : ℕ} (hs : 0 < s), ‖vec ν (window ν hS f hs)‖ ≤ C := by
  choose C hc h using fun γ : Cubic => pair_cap hν hS hf (seed.rotate γ)
  have hpos : 0 < ∑ γ, C γ := Finset.sum_pos (fun _ _ => hc _) Finset.univ_nonempty
  refine ⟨(48:ℝ)⁻¹ * ∑ γ, C γ,mul_pos (by norm_num) hpos,fun {s} hs => ?_⟩
  rw [window_eq,map_smul,map_sum,norm_smul_of_nonneg (by norm_num : 0 ≤ (48:ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans
    (Finset.sum_le_sum fun γ _ => (centered_cap ν _).trans (h γ hs))) (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
