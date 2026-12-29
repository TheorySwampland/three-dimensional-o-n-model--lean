module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Directional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Rounding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Splice

/-! A path with affine physical coordinates may be rounded on
the auxiliary mesh. Every actual endpoint reading is recovered in
the nested limit, without changing the exterior observable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Filter
open scoped Topology
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {r t D : ℝ} {m n : ℕ}
    {U : Ultrafilter (ℝ × ι)} {W : ι → Stress.Fixed.Observable}
    {x : ℝ → ι → Fin m → Site} {X : ι → Fin m → Stress.Fixed.Observable}

theorem affine (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hw : ∀ i, TestBound (W i) 1) (hX : ∀ k, Priced l N (fun i => X i k))
    (hx : ∀ᶠ u in 𝓝 t, ∃ r > (0:ℝ), r ≤ 1 ∧
      ∀ᶠ i in l, Clear (N i) r (W i) (x u i))
    (hU : (U : Filter (ℝ × ι)) ≤ (𝓝[>] (0:ℝ)).curry l)
    (e : Fin n ≃ Fin m × Fin 3) (v : Fin n → ℝ)
    (hv : ∀ᶠ u in 𝓝 t, ∀ k j, Tendsto (fun i =>
      (x u i k j:ℝ)/N i - (x t i k j:ℝ)/N i)
      l (𝓝 ((u-t)*v (e.symm (k,j)))))
    (he : Tendsto (differences e N (x t) W X v) (U : Filter (ℝ × ι)) (𝓝 D)) :
    Response (U : Filter (ℝ × ι)) (fun z => z.1⁻¹)
      (fun u z => value (W z.2) (x u z.2) (X z.2)) t D := by
  obtain ⟨r,hr,hu,hc⟩ := hx.self_of_nhds
  refine directional (t := t) (g := fun u i => value (W i) (x u i) (X i)) ht hn hw hr hu hX hc hU e v ?_ he
  have ho : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun z : ℝ => 2*z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using ho.const_mul (2:ℝ)
  have ha : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < 2*z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact mul_pos (by norm_num) hz
  filter_upwards [hx,hv] with u hi hj
  obtain ⟨b,hb,hb',hg⟩ := hi
  refine (change ht hn hw hb hb' hX
    (x := fun z : ℝ × ι => x u z.2)
    (y := fun z => move e ⌊z.1*N z.2⌋₊ (x t z.2) (ticks ι id v t u z))
    (eventually_curry_iff.mpr (.of_forall fun _ => hg)) hs ha ?_).mono_left hU
  refine eventually_curry_iff.mpr ?_
  filter_upwards [self_mem_nhdsWithin] with s h'
  exact rounding hn (show 0 < s from h') e (fun j => (u-t)*v j) hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
