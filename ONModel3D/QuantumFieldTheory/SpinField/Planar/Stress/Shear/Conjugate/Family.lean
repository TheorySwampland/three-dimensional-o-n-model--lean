module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Conjugate.Derivative

/-! A displaced dilation has nonnegative quadratic form on finite
magnetic words. The exceptional centers are avoided simultaneously for
all the words in a finite family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Stress.Geometry Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Insertion.Radial
namespace Conjugate

open WardFlux.Chart (den move)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2} {j : Fin 3}
    {m n : ℕ} {x : Config 2 n} {y : Config 2 m}

variable {ι : Type} [Fintype ι]

def shifted (j : Fin 3) (t : ℝ) (ht : 0 < stretch t) (w : Word) (ha : Avoids j t w.point) : Word :=
  (shift_good ht w.good ha).word w.label

theorem word_conjugate (hc : G.IsConformal (fun _ => Δ)) (ht : 0 < stretch t)
    (v w : Word) (hv : Avoids j t v.point) (hw : Avoids j t w.point) :
    stretch t * (jac Δ j t v.point * jac Δ j t w.point *
      ⟪vector G Δ (shifted j t ht v hv), Word.D G Δ (shifted j t ht w hw)⟫) =
    (1 + t ^ 2) * ⟪vector G Δ v, Word.D G Δ w⟫ -
      t * (⟪vector G Δ v, Word.P G Δ j w⟫ + ⟪vector G Δ v, Word.K G Δ j w⟫) := by
  rw [vector_eq_state, vector_eq_state G Δ v]
  exact conjugate hc ht v.good hv w.good hw v.label w.label

theorem combine_conjugate (hc : G.IsConformal (fun _ => Δ)) (ht : 0 < stretch t)
    (a : ι → Word) (c : ι → ℝ) (ha : ∀ k, Avoids j t (a k).point) :
    let b := fun k => shifted j t ht (a k) (ha k)
    let d := fun k => c k * jac Δ j t (a k).point
    stretch t * ⟪combine b d (vector G Δ), combine b d (Word.D G Δ)⟫ =
    (1 + t ^ 2) * ⟪combine a c (vector G Δ), combine a c (Word.D G Δ)⟫ -
      t * ⟪combine a c (vector G Δ),
        combine a c (Word.P G Δ j) + combine a c (Word.K G Δ j)⟫ := by
  dsimp only
  rw [inner_add_right, inner_combine, inner_combine, inner_combine, inner_combine]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  linear_combination c k * c l * word_conjugate hc ht (a k) (a l) (ha k) (ha l)

private theorem avoid_at_boundary {s : ℝ} (hs : s ^ 2 = 1) (a : ι → Word) (j : Fin 3) :
    ∀ᶠ z in 𝓝 (1 : ℝ), ∀ k, Avoids j (s * z) (a k).point := by
  have hr : radius (s • axis (d := 2) j) = 1 := by
    apply (sq_eq_sq₀ (show 0 ≤ radius _ from Real.sqrt_nonneg _) zero_le_one).mp
    rw [radius_sq, smul_dotProduct, dotProduct_smul, ← radius_sq, smul_eq_mul, smul_eq_mul,
      WardFlux.Chart.radius_axis, one_pow, mul_one, ← sq, hs]
  refine eventually_all.mpr fun k => eventually_all.mpr fun l => ?_
  have hn : s • axis j ≠ (a k).point l := fun h =>
    ((a k).inside l).ne ((congrArg radius h.symm).trans hr)
  have hc : Continuous (fun z : ℝ => (s * z) • axis (d := 2) j) := by fun_prop
  have he : Tendsto (fun z : ℝ => (s * z) • axis (d := 2) j) (𝓝 1) (𝓝 (s • axis j)) := by
    simpa using hc.tendsto 1
  exact (he.eventually (eventually_ne_nhds hn)).mono fun _ h => Ne.symm h

theorem boundary (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (a : ι → Word) (c : ι → ℝ) (j : Fin 3) {s : ℝ} (hs : s ^ 2 = 1) :
    s * ⟪combine a c (vector G Δ),
      combine a c (Word.P G Δ j) + combine a c (Word.K G Δ j)⟫ ≤
    2 * ⟪combine a c (vector G Δ), combine a c (Word.D G Δ)⟫ := by
  let u := combine a c (vector G Δ)
  let d := ⟪u, combine a c (Word.D G Δ)⟫
  let p := ⟪u, combine a c (Word.P G Δ j) + combine a c (Word.K G Δ j)⟫
  have ht : Tendsto (fun z : ℝ => s * z) (𝓝[<] 1) (𝓝 s) := by
    simpa using ((tendsto_id (α := ℝ)).mono_left
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Iio 1))).const_mul s

  have hh := ((ht.pow 2).const_add 1).mul_const d
  rw [hs, one_add_one_eq_two] at hh
  refine le_of_tendsto_of_tendsto (ht.mul_const p) hh ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (avoid_at_boundary hs a j), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds zero_lt_one)]
      with z ha hz hp
  have hpos : 0 < stretch (s * z) := by
    rw [stretch, mul_pow, hs, one_mul]
    exact sub_pos.mpr (pow_lt_one₀ hp.le hz two_ne_zero)
  have he := combine_conjugate hc hpos a c ha
  exact sub_nonneg.mp (he ▸ mul_nonneg hpos.le
    (dilation_nonneg hc hb (fun k => shifted j (s * z) hpos (a k) (ha k))
      (fun k => c k * jac Δ j (s * z) (a k).point)))

end Conjugate
end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
