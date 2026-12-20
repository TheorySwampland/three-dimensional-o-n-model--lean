module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Ray
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The logarithmic curvature test, its stability under pointwise limits,
and the endpoint tangent bound. Positivity at the origin is only needed
when taking logarithms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Filter Set
open scoped Topology

structure RayBound (F : ℝ → ℝ) : Prop where
  origin : ∀ t, 0 ≤ t → F 0 ≤ F t
  concave : 0 < F 0 → ConcaveOn ℝ (Ici 0) (fun t => Real.log (F t))

variable {F G H : ℝ → ℝ}

theorem rayBound_of_deriv (h0 : ∀ t, 0 ≤ t → F 0 ≤ F t)
    (h1 : ∀ t, HasDerivAt F (G t) t) (h2 : ∀ t, HasDerivAt G (H t) t)
    (h3 : ∀ t, 0 ≤ t → 0 < F t → F t * H t ≤ (G t)^2) : RayBound F := by
  refine ⟨h0,?_⟩
  intro hp
  have ht (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : 0 < F t := hp.trans_le (h0 t ht)
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := G / F) (f'' := fun t => (H t * F t - G t * G t) / (F t)^2) ?_ ?_ ?_ ?_
  · exact fun t h => ((h1 t).log (ht t h).ne').continuousAt.continuousWithinAt
  · exact fun t h => ((h1 t).log (ht t (interior_subset h)).ne').hasDerivWithinAt
  · exact fun t h => ((h2 t).div (h1 t) (ht t (interior_subset h)).ne').hasDerivWithinAt
  · intro t h
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rw [sub_nonpos,mul_comm,← sq]
    exact h3 _ (interior_subset h) (ht _ (interior_subset h))

theorem RayBound.of_tendsto {α : Type} {l : Filter α} [l.NeBot] {f : α → ℝ → ℝ}
    (hf : ∀ᶠ i in l, RayBound (f i))
    (hl : ∀ t, 0 ≤ t → Tendsto (fun i => f i t) l (𝓝 (F t))) : RayBound F := by
  have h0 (t : ℝ) (ht : 0 ≤ t) : F 0 ≤ F t := by
    apply le_of_tendsto_of_tendsto (hl 0 le_rfl) (hl t ht)
    filter_upwards [hf] with i hi using hi.origin _ ht
  refine ⟨h0,?_⟩
  intro hp
  have hlog (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) := (hl t ht).log (hp.trans_le (h0 _ ht)).ne'
  refine ⟨convex_Ici _,?_⟩
  intro u hu v hv a b ha hb hab
  have ht := convex_Ici (𝕜 := ℝ) (0 : ℝ) hu hv ha hb hab
  apply le_of_tendsto_of_tendsto (((hlog u hu).const_mul a).add ((hlog v hv).const_mul b))
    (hlog _ ht)
  filter_upwards [hf,(hl 0 le_rfl).eventually (lt_mem_nhds hp)] with i hi hi0
  exact (hi.concave hi0).2 hu hv ha hb hab

theorem RayBound.tangent (h : RayBound F) (hp : 0 < F 0) {g : ℝ} (hd : HasDerivAt F g 0) :
    F 1 / F 0 ≤ Real.exp (g / F 0) := by
  have h1 := hp.trans_le (h.origin 1 zero_le_one)
  have hs := (h.concave hp).slope_le_of_hasDerivAt (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr zero_le_one) zero_lt_one (hd.log hp.ne')
  rw [← Real.log_le_iff_le_exp (div_pos h1 hp),Real.log_div h1.ne' hp.ne']
  simpa [slope_def_field] using hs

theorem Regular.ray {ι : Type} [DecidableEq ι] [Fintype ι] {w : Poly ι} {l : List (ι → ℝ)}
    {d : ℕ} (hw : Regular (l.length + d) w) (hl : ∀ b ∈ l, 0 ≤ b)
    {r a : ι → ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    RayBound (fun t : ℝ => value (mix l w) (r + t • a)) := by
  refine rayBound_of_deriv (G := fun t => value (diff a (mix l w)) (r + t • a))
    (H := fun t => value (diff a (diff a (mix l w))) (r + t • a))
    ?_ (value_deriv _ _ _) (value_deriv _ _ _) ?_
  · intro t ht
    rw [zero_smul,add_zero]
    exact value_mono (mix_nonneg hw.nonneg hl) hr
      (le_add_of_nonneg_right (smul_nonneg ht ha))
  · intro t ht hp
    exact hw.ray_curvature hl (add_nonneg hr (smul_nonneg ht ha)) hp _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
