module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.UnitMoment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.UnitControl

/-! Dominated convergence of the charged affine shells. The leading
angular projector fixes all rotations and all traceless affine components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open Critical.Interaction hiding radius
open QFTInfra.CFT

variable {Δ : ℝ} {n : ℕ} {y : Config 2 n}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)}

theorem width_tendsto_pos : Tendsto width atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨width_tendsto, Eventually.of_forall width_pos⟩

theorem affineDensity_tendsto (hl : Leading G K Δ) (hg : G.IsConservedTraceless)
    (l : Fin n → Fin 2) (hy : Function.Injective y) (i : Fin n) (a b : Fin 3)
    (u : Point 2) :
    Tendsto (fun k => affineDensity G l y i a b k u) atTop
      (𝓝 (K n l y * (shellProfile Δ (radius u) * u b * u a))) := by
  by_cases hu : u = 0
  · simp [hu, affineDensity]
  have ht (t : Fin 3) : Tendsto (fun k => scaledEntry G l y i t b k u) atTop
      (𝓝 (K n l y * leadingEntry Δ t b u)) :=
    (hl.entry_limit hg l hy i hu t b).comp width_tendsto_pos
  have he := (tendsto_finsetSum Finset.univ fun t _ =>
    (ht t).mul_const (unitPartial t u)).mul_const (u a)
  simp only [mul_assoc (K n l y), ← Finset.mul_sum, leading_traction Δ b u] at he
  exact he

theorem affine_tendsto (hl : Leading G K Δ) (hg : G.IsConformal (fun _ => Δ))
    (hc : UnitControl G) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (i : Fin n) (a b : Fin 3) :
    Tendsto (fun k => affine G l i a b k y) atTop
      (𝓝 (K n l y * firstCoefficient Δ a b)) := by
  obtain ⟨F, hi, hF⟩ := hc n l i a b {y} isCompact_singleton
    (by simpa only [Set.mem_singleton_iff, forall_eq] using hy)
  let f := fun u : Point 2 => K n l y * (shellProfile Δ (radius u) * u b * u a)
  have ht : Tendsto (fun k => ∫ u, affineDensity G l y i a b k u) atTop
      (𝓝 (∫ u, f u)) := by
    refine tendsto_integral_filter_of_dominated_convergence F ?_ ?_ hi
      (ae_of_all _ (affineDensity_tendsto hl hg.stress l hy i a b))
    · exact (apart_at hy).mono fun _ h =>
        (affineDensity_continuous hg h l i a b).aestronglyMeasurable
    exact hF.mono fun _ h => ae_of_all _ (h y rfl)
  unfold f at ht
  rw [integral_const_mul] at ht
  simp only [affine_integral, firstCoefficient, moment2, mul_neg]
  exact ht.neg

theorem affine_shell (hl : Leading G K Δ) (hg : G.IsConformal (fun _ => Δ))
    (hc : UnitControl G) (l : Fin n → Fin 2) (i : Fin n) (a b : Fin 3) :
    ShellLimit (affine G l i a b) (fun y => K n l y * firstCoefficient Δ a b) := by
  refine ⟨fun _ hy => affine_tendsto hl hg hc l hy i a b, ?_⟩
  intro L hL hd
  obtain ⟨F, hi, hF⟩ := hc n l i a b L hL hd
  refine ⟨∫ u, F u, ?_⟩
  filter_upwards [hF] with k hk y hy
  rw [affine_integral, norm_neg]
  exact norm_integral_le_of_norm_le hi (ae_of_all _ (hk y hy))

theorem trace_first (hl : Leading G K Δ) (hg : G.IsConformal (fun _ => Δ))
    (hc : UnitControl G) (ht : HasStressThreePoint G Δ) (hK : UnitTwoPoint K Δ) :
    3 * firstCoefficient Δ 0 0 = Δ := by
  have hlim := tendsto_finsetSum Finset.univ fun a _ =>
    affine_tendsto hl hg hc (Pole.colors 0 0) Pole.injective 0 a a
  have he (a : Fin 3) :
      K 2 (Pole.colors 0 0) Pole.centers * firstCoefficient Δ a a = firstCoefficient Δ 0 0 := by
    rw [Pole.magnetic hK, ite_eq_left rfl, one_mul, firstCoefficient_diag]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hlim
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [apart_at Pole.injective] with j hj
  exact (Pole.dilation_pole hg ht hj 0 0).symm

theorem affine_normalized (hl : Leading G K Δ) (hg : G.IsConformal (fun _ => Δ))
    (hc : UnitControl G) (ht : HasStressThreePoint G Δ) (hK : UnitTwoPoint K Δ)
    (l : Fin n → Fin 2) (i : Fin n) (a b : Fin 3) :
    ShellLimit (affine G l i a b) (fun y => if a = b then Δ/3 * K n l y else 0) := by
  refine (affine_shell hl hg hc l i a b).congr (fun _ _ _ => rfl) ?_
  intro z _
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, firstCoefficient_diag]
    have h₀ : firstCoefficient Δ 0 0 = Δ / 3 := by
      linarith only [trace_first hl hg hc ht hK]
    rw [h₀, mul_comm]
  rw [ite_eq_right hab, firstCoefficient_off Δ hab, mul_zero]

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
