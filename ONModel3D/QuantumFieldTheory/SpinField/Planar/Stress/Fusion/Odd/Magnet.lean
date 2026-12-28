module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Radial

/-!
# Magnetic vectors at the center of the radial ball

A normalized single leg is a Cauchy family because its two-parameter
Gram function depends only on the product of the two scales. The unit
two-point function gives an orthonormal limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Scaling NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction hiding radius
open Stress.Geometry Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

namespace Magnet

def center := (1/2 : ℝ) • axisTime

theorem center_nonzero : center ≠ 0 := by
  intro h
  have hh := congrFun h 0
  norm_num [center] at hh

theorem center_inside : radius center < 1 := by
  rw [center, radius_smul (by norm_num : (0:ℝ) ≤ 1/2), radius_axisTime]
  norm_num

def leg := Layer.one center center_nonzero center_inside

def base (K : Kernel 2) (Δ : ℝ) (i : Fin 2) : Space (magneticExtension K) Δ :=
  vector (magneticExtension K) Δ (leg i)

def approach (K : Kernel 2) (Δ : ℝ) (i : Fin 2) (s : ℝ) :=
  Layer.normalized (magneticExtension K) Δ s (base K Δ i)

def state (K : Kernel 2) (Δ : ℝ) (i : Fin 2) :=
  limUnder (𝓝[>] (0:ℝ)) (approach K Δ i)

theorem value (h : UnitTwoPoint K Δ) (i j : Fin 2) :
    ((leg i).scale Δ)⁻¹ * Layer.readZero K (leg i) j = if i = j then 1 else 0 := by
  have hs : (leg i).scale Δ = radius center ^ (2 * Δ) := by
    change (∏ _ : Fin 1, radius center ^ (2*Δ)) = _
    rw [Fin.prod_univ_one]
  have hl : Fin.append (fun _ : Fin 1 => i) (fun _ : Fin 1 => j) = ![i,j] := by
    funext k
    fin_cases k <;> rfl
  have hp : Fin.append (fun _ : Fin 1 => inversion center) (fun _ : Fin 1 => (0:Point 2)) =
      ![inversion center,0] := by
    funext k
    fin_cases k <;> rfl
  have he : Layer.readZero K (leg i) j =
      if i = j then radius (inversion center) ^ (-2 * Δ) else 0 := by
    change K 2 (Fin.append (fun _ : Fin 1 => i) (fun _ : Fin 1 => j))
      (Fin.append (fun _ : Fin 1 => inversion center) (fun _ : Fin 1 => (0 : Point 2))) = _
    erw [hl,hp,h i j _ _ (inv_ne center_nonzero),sub_zero]
    rfl
  have h₀ := radius_pos center_nonzero
  rw [hs,he,inv_radius center_nonzero,Real.inv_rpow h₀.le,neg_mul,Real.rpow_neg h₀.le,inv_inv]
  split
  · exact inv_mul_cancel₀ (Real.rpow_pos_of_pos h₀ _).ne'
  exact mul_zero _

private theorem product_near :
    Tendsto (fun p : ℝ × ℝ => p.1*p.2) ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝[>] 0) := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [Function.comp_def,zero_mul] using!
      (ht.comp (tendsto_fst (g := 𝓝[>] (0:ℝ)))).mul (ht.comp tendsto_snd)
  filter_upwards [tendsto_fst.eventually Layer.eventually_unit,
    tendsto_snd.eventually Layer.eventually_unit] with p h₁ h₂ using mul_pos h₁.1 h₂.1

theorem gram (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (i j : Fin 2) :
    Tendsto (fun p : ℝ × ℝ => ⟪approach K Δ i p.1,approach K Δ j p.2⟫_ℝ)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (if i = j then 1 else 0)) := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  rw [← value h.normalization]
  refine ((Layer.one_limit hc hb h.analytic center center_nonzero center_inside j (leg i)).comp
    product_near).congr' ?_
  filter_upwards [tendsto_fst.eventually Layer.eventually_unit,
    tendsto_snd.eventually Layer.eventually_unit] with p h₁ h₂
  simp only [Function.comp_apply,approach,base,Layer.normalized,smul_apply,
    real_inner_smul_left,real_inner_smul_right,flow_inner hc hb h₁ h₂,
    Real.mul_rpow h₁.1.le h₂.1.le,mul_inv,leg]
  ring

private theorem cauchy {G : ScalarStressKernel 2 (Fin 2)} {u : ℝ → Space G Δ} {c : ℝ}
    (h : Tendsto (fun z : ℝ × ℝ => ⟪u z.1,u z.2⟫_ℝ)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 c)) :
    Cauchy (Filter.map u (𝓝[>] (0:ℝ))) := by
  refine cauchy_map_iff.mpr ⟨inferInstance,tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
  have hn : Tendsto (fun z => ‖u z‖^2) (𝓝[>] 0) (𝓝 c) := by
    simpa only [Function.comp_def,id_eq,real_inner_self_eq_norm_sq] using
      h.comp (tendsto_id.prodMk tendsto_id)
  have hz := (hn.comp tendsto_fst).sub (h.const_mul 2) |>.add (hn.comp tendsto_snd)
  rw [show c - 2*c + c = 0 by ring] at hz
  simpa only [Function.comp_apply,dist_eq_norm,← norm_sub_sq_real,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hz.sqrt

theorem limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (i : Fin 2) :
    Tendsto (approach K Δ i) (𝓝[>] 0) (𝓝 (state K Δ i)) :=
  tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (cauchy (gram hν hS h i i)))

theorem inner (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (i j : Fin 2) :
    ⟪state K Δ i,state K Δ j⟫_ℝ = if i = j then 1 else 0 := by
  have h₁ := (limit hν hS h i).inner (𝕜 := ℝ) (limit hν hS h j)
  have h₂ : Tendsto (fun s => ⟪approach K Δ i s,approach K Δ j s⟫_ℝ)
      (𝓝[>] 0) (𝓝 (if i = j then 1 else 0)) := by
    simpa only [Function.comp_def,id_eq] using
      (gram hν hS h i j).comp (tendsto_id.prodMk tendsto_id)
  exact tendsto_nhds_unique h₁ h₂

theorem eigen (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (i : Fin 2) :
    Eigen (magneticExtension K) Δ Δ (state K Δ i) := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  intro t ht
  have hm : Tendsto (fun s : ℝ => t*s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using
        (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
          tendsto_id.mono_left nhdsWithin_le_nhds).const_mul t
    filter_upwards [Layer.eventually_unit] with s hs using mul_pos ht.1 hs.1
  have hl := limit hν hS h i
  have hp := (hl.comp hm).const_smul (t^Δ)
  refine tendsto_nhds_unique ((flow (magneticExtension K) Δ t).continuous.tendsto _ |>.comp hl)
    (hp.congr' ?_)
  filter_upwards [Layer.eventually_unit] with s hs
  simp only [Function.comp_apply, approach,Layer.normalized,smul_apply, map_smul,
    flow_mul hc hb ht hs, Real.mul_rpow ht.1.le hs.1.le,mul_inv,smul_smul,
    ← mul_assoc,mul_inv_cancel₀ (Real.rpow_pos_of_pos ht.1 Δ).ne',one_mul]

end Magnet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
