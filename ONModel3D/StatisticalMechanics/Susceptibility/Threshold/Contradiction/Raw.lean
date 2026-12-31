module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Support
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Cap

/-! The uncentered version of the actual reference window. Expressing it
in the magnetic units of the frame introduces a factor of the axial
two-point function in every summand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction

open PhaseDiagram Synchronous Determinant QuantumFieldTheory.SpinField
open Critical Planar.Scaling Thermal
open Bond.Single.Outer (seed seed_windows)
open Bond.Single.Germ (price price_nonneg sample_spread spread link link_read)
open Infrared (Cubic sample)
open Projection (vec inner_vec)
open scoped InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {a : Spacing} {s R : ℕ}

def raw (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing) : Reading :=
  (48:ℝ)⁻¹ • ∑ γ : Cubic, sample hS z a (seed.rotate γ)

def amount (G : Determinant.Frame) (z : Spacing → Spacing) (a : Spacing) (j : Label) : ℝ :=
  (48:ℝ)⁻¹ * price z a (seed.rotate j.1) j.2 * G.a^2

theorem amount_nonneg (G : Determinant.Frame) (z : Spacing → Spacing) (a : Spacing) (j : Label) :
    0 ≤ amount G z a j :=
  mul_nonneg (mul_nonneg (by norm_num)
    (price_nonneg _ _ (seed_windows.inner.admissible.rotate j.1) _)) (sq_nonneg _)

theorem expansion (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (G : Determinant.Frame) (ha : G.a ^ 2 ≠ 0) (hr : 1 ≤ R) (hg : G.site = Decay.Tensor.corner R) :
    raw hS z a = ∑ j ∈ labels a, amount G z a j • G.W (place R j).1 (place R j).2 := by
  rw [raw,Finset.smul_sum,labels,Finset.sum_sigma]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [sample_spread hS z a (seed_windows.inner.admissible.rotate γ),spread,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : link j.1 j.2 = dipole j := by
    ext σ
    rw [link_read,dipole_apply]
  simp only [amount,Determinant.Frame.W,place,hg,Decay.Chain.corner_point hr,smul_smul,
    mul_inv_cancel_right₀ ha,he]

theorem window_cov (ν : Bond.State) (hS : IsRawField S) (f : RealTest) (hs : 0 < s)
    (Y : Reading) :
    cov ν (Orbit.window ν hS f hs) Y =
      cov ν (raw hS (probeUnit ν S f) (reciprocal s hs)) Y := by
  have he (X : Reading) : Infrared.center ν X = X - E ν X • (1 : Reading) := by
    ext σ
    simp only [Infrared.center,E_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
      ContinuousMap.const_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
  rw [Orbit.window_eq,raw]
  simp only [he,cov,smul_mul_assoc,Finset.sum_mul,sub_mul,one_mul,map_smul,map_sum,
    map_sub,smul_eq_mul,E_one,mul_one,Finset.sum_sub_distrib]
  simp only [← Finset.sum_mul]
  ring

theorem raw_bound (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) :
    ∃ C : ℝ, ∀ {s : ℕ} (hs : 0 < s),
      E ν (raw hS (probeUnit ν S f) (reciprocal s hs)) ≤ C := by
  choose C _ h using fun γ : Cubic => Orbit.pair_cap hν hS hf (seed.rotate γ)
  refine ⟨(48:ℝ)⁻¹ * ∑ γ, C γ,fun {s} hs => ?_⟩
  rw [raw,map_smul,map_sum,smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ _ => ?_) (by norm_num)
  have he : ‖vec ν 1‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq,inner_vec,one_mul,E_one,one_pow]
  have hc := real_inner_le_norm (vec ν (sample hS (probeUnit ν S f) (reciprocal s hs)
    (seed.rotate γ))) (vec ν 1)
  rw [inner_vec,mul_one,he,mul_one] at hc
  exact hc.trans (h γ hs)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction
end
