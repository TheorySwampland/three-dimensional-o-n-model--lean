module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Bare

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! A single vector at unit radius determines the separated insertion at
all distances, including configurations inside the unit sphere. -/

variable {G F : ScalarStressKernel 2 (Fin 2)} {Δ p t ρ C : ℝ} {c : Fixed.Part}

variable {E : ScalarStressKernel 2 (Fin 2)} {q a : ℝ} {n : ℕ}
  {v w : Space G Δ} {y : Config 2 n}

theorem Backward.proportional {u z : ℝ → Space G Δ}
    (hu : Backward G Δ p u) (hz : Backward G Δ q z)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (he : u 1 = a • z 1) (ht : UnitRadius t) :
    u t = a • z t := by
  have h₀ : flow G Δ t (u t - a • z t) = 0 := by
    rw [map_sub,map_smul,hu.restore ht,hz.restore ht,he,sub_self]
  have h₁ : flow G Δ t (u (t*t) - a • z (t*t)) = u t - a • z t := by
    rw [map_sub,map_smul,hu.agrees _ _ ht ht,hz.agrees _ _ ht ht]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc
    _ = ⟪u t-a • z t,flow G Δ t (u (t*t) - a • z (t*t))⟫_ℝ := by rw [h₁]
    _ = 0 := by rw [← flow_symm hc hb ht,h₀,inner_zero_left]

theorem small_radius (hy : Function.Injective (Fixed.Gap.withCenter y)) :
    ∃ t : ℝ, UnitRadius t ∧ ∀ i, 1 < radius ((t⁻¹ • y) i) := by
  have hne (i) : y i ≠ 0 :=
    fun h => (Fin.cons_injective_iff.mp hy).1 ⟨i,h⟩

  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, t < radius (y i) :=
    eventually_all.mpr fun i =>
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (Geometry.radius_pos (hne i)))
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)
  obtain ⟨t,ht,h₁',he'⟩ := (((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (h₁.and he))).exists
  refine ⟨t,⟨ht,h₁'.le⟩,fun i => ?_⟩
  rw [Pi.smul_apply,Geometry.radius_smul (inv_pos.mpr ht).le,
    lt_inv_mul_iff₀ ht,mul_one]
  exact he' i

theorem Visible.target_smul (hv : Visible G F Δ p c v) (hw : Visible G E Δ q c w)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (he : v = a • w) (l : Fin n → Fin 2) (hy : Function.Injective (Fixed.Gap.withCenter y)) :
    Fixed.Gap.target F c l y = a * Fixed.Gap.target E c l y := by
  obtain ⟨u,hu,rfl,hU⟩ := hv
  obtain ⟨z,hz,rfl,hZ⟩ := hw
  obtain ⟨r,hr,hs⟩ := small_radius hy
  have hd : Function.Injective (r⁻¹ • y) := fun _ _ h =>
    (Fin.cons_injective_iff.mp hy).2 (smul_right_injective _ (inv_pos.mpr hr.1).ne' h)

  have h₁ := hU r hr (external l hd hs)
  have h₂ := hZ r hr (external l hd hs)
  rw [hu.proportional hz hc hb he hr, real_inner_smul_left, h₂, external_outer] at h₁
  change a * Fixed.Gap.target E c l (r • r⁻¹ • y) =
    Fixed.Gap.target F c l (r • r⁻¹ • y) at h₁
  rw [smul_inv_smul₀ hr.1.ne'] at h₁
  exact h₁.symm

theorem Visible.target_zero (hv : Visible G F Δ p c 0)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (l : Fin n → Fin 2) (hy : Function.Injective (Fixed.Gap.withCenter y)) :
    Fixed.Gap.target F c l y = 0 := by
  simpa only [zero_mul] using hv.target_smul hv hc hb (a := 0) (by simp) l hy

theorem Visible.presents (hv : Visible G F Δ p c v) (hw : Visible G E Δ q c w)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) (he : v = a • w)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {m : ℕ → ℕ} {Z : Fixed.Gap.Local c m} (hZ : Z.Presents ν z F 1) :
    Z.Presents ν z E a := by
  refine hZ.change (fun l _ hy => ?_)
  rw [one_mul]
  exact hv.target_smul hw hc hb he l hy

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
