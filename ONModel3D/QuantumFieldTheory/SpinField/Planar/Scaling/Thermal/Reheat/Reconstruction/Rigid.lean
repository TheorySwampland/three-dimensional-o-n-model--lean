module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Travel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Point.Variation

/-! Rigidity of separated readings in the original units. Dyadic
indices are used only to apply the displacement estimate. The missing
indices of a sparse subsequence carry zero multiplier, so they impose
no estimate on another physical row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction

open Critical Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Stress (position)
open Stress.Fixed.Construction.Magnetic (dyadic_subsequence lift_of_ratio)
open Harmonic.Magnetic (mesh)
open Harmonic.Spatial (Lift)
open Heat.Component (reading reading_eq)
open Length (Band)
open scoped Topology

variable {a z : ℕ → Spacing} {b : ℕ → Band} {n : ℕ} {D r : ℝ}
    {x y : ℕ → Fin n → Site} {X : Config 2 n}

private theorem along {v : ℕ → ℕ} (hv : StrictMono v) (ha : Vanishing a) (hD : 0 < D)
    (hb : BoxBound (fun j => XY.freeState (b j)) a (fun j _ => z j) D)
    (hr : 0 < r) (ht : Tendsto (fun j => (mesh (v j)).val / (a j).val) atTop (𝓝 r)) :
    Separated (Function.extend v b (fun _ => b 0))
      (Function.extend v (fun j => (z j).val) (fun _ => 0)) := by
  constructor
  · intro k
    by_cases hk : ∃ j, v j = k
    · obtain ⟨j,rfl⟩ := hk
      rw [hv.injective.extend_apply]
      exact (z j).property.le
    rw [Function.extend_apply' _ _ _ hk]
  intro t ht'
  let d := t / (r+1)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨cap D d, cap_pos hD hd, ?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hb.and
    ((Tendsto.eventually_le_const (half_pos hd) ha).and (ht.eventually_le_const (lt_add_one r))))
  filter_upwards [eventually_ge_atTop (v m)] with k hk u hu
  by_cases hk' : ∃ j, v j = k
  · obtain ⟨j,rfl⟩ := hk'
    rw [hv.injective.extend_apply,hv.injective.extend_apply]
    obtain ⟨⟨hi,hw⟩,hj,hv'⟩ := hm j (hv.le_iff_le.mp hk)
    refine separated hi hD hd hj hw u ?_
    have hv'' := (div_le_iff₀ (a j).property).mp hv'
    have hx : t ≤ (mesh (v j)).val * ‖u‖ := by
      change t ≤ ((2:ℝ)^(v j))⁻¹ * ‖u‖
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      exact hu
    unfold d
    refine (div_le_iff₀' (by positivity : 0 < r+1)).mpr ?_
    refine hx.trans (mul_le_mul hv'' (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _) (mul_nonneg (by positivity) (a j).property.le) |>.trans_eq ?_)
    ring
  · rw [Function.extend_apply' _ _ _ hk', zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
    exact (cap_pos hD hd).le

private theorem dyadic {v : ℕ → ℕ} (hv : StrictMono v) (ha : Vanishing a) (hD : 0 < D)
    (hb : BoxBound (fun j => XY.freeState (b j)) a (fun j _ => z j) D)
    (hr : 0 < r) (ht : Tendsto (fun j => (mesh (v j)).val / (a j).val) atTop (𝓝 r))
    (l : Fin n → Fin 2) (hi : Function.Injective X)
    (hx : Lift atTop v x X) (hy : Lift atTop v y X) :
    Tendsto (fun j => (z j).val ^ n * spinMoment (XY.freeState (b j)) l (x j) -
      (z j).val ^ n * spinMoment (XY.freeState (b j)) l (y j)) atTop (𝓝 0) := by
  let F (k : ℕ) := reading (XY.freeState (Function.extend v b (fun _ => b 0) k).val)
    (Function.extend v (fun j => (z j).val) (fun _ => 0) k) l
  have hm : Spot.Motion.{0} F := motion (along hv ha hD hb hr ht) l
  have hu := Spot.Motion.rigid hm hv.tendsto_atTop hi hx hy
  simpa only [F, hv.injective.extend_apply,reading_eq] using hu

theorem rigid (ha : Vanishing a) (hD : 0 < D)
    (hb : BoxBound (fun j => XY.freeState (b j)) a (fun j _ => z j) D)
    (l : Fin n → Fin 2) (hi : Function.Injective X)
    (hx : Tendsto (fun j => position (a j) ∘ x j) atTop (𝓝 X))
    (hy : Tendsto (fun j => position (a j) ∘ y j) atTop (𝓝 X)) :
    Tendsto (fun j => (z j).val ^ n * spinMoment (XY.freeState (b j)) l (x j) -
      (z j).val ^ n * spinMoment (XY.freeState (b j)) l (y j)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨φ,v,r,hφ,hv,hr,ht⟩ := dyadic_subsequence (a := a ∘ u) (ha.comp hu)
  obtain ⟨ψ,hψ,hvψ⟩ := strictMono_subseq_of_tendsto_atTop hv
  let k := u ∘ (φ ∘ ψ)
  have hk : Tendsto k atTop atTop := hu.comp (hφ.comp hψ).tendsto_atTop
  have hdy : Function.Injective (fun i => r • X i) := fun i j hij =>
    hi (smul_right_injective _ hr.ne' hij)
  have hm : Tendsto (fun j => (mesh ((v ∘ ψ) j)).val / (a (k j)).val) atTop (𝓝 r) :=
    ht.comp hψ.tendsto_atTop
  have hl := lift_of_ratio (a := a ∘ k) (x := x ∘ k) hm (hx.comp hk)
  have hl' := lift_of_ratio (a := a ∘ k) (x := y ∘ k) hm (hy.comp hk)
  exact ⟨φ ∘ ψ, dyadic (a := a ∘ k) (z := z ∘ k) (b := b ∘ k) hvψ
    (ha.comp hk) hD (hk.eventually hb) hr hm l hdy hl hl'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
