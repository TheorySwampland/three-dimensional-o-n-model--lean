module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Step

/-! Lift a directional estimate to the operator norm and compare the
formal matrix product with the actual composition of two polynomial
values. The direction index is independent of the visit index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Family ι X (E →L[ℝ] F)} {B : Family ι X (X →L[ℝ] E)}
    {y : ℕ → ι → X}

theorem norm_direction :
    (fun z : ι × X => NormedSpace.normalize z.2) =O[l ×ˢ ⊤] fun _ => (1:ℝ) := by
  refine isBigO_of_le _ fun z => ?_
  rw [norm_one]
  by_cases h : z.2 = 0
  · simp [h]
  exact (NormedSpace.norm_normalize h).le

theorem Agree.operator {f g : ℕ → ι → X →L[ℝ] E}
    (h : Agree (l ×ˢ ⊤) (a ∘ Prod.fst)
      (fun m (z : ι × X) => f m z.1 (NormedSpace.normalize z.2))
      (fun m z => g m z.1 (NormedSpace.normalize z.2))) :
    Agree l a f g := by
  intro N
  filter_upwards [h N] with m hm
  obtain ⟨C,hC,hc⟩ := hm.exists_pos
  obtain ⟨s,hs,t,ht,hst⟩ := eventually_prod_iff.mp hc.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hs] with i hi
  let L := f m i - g m i
  refine L.opNorm_le_bound (mul_nonneg hC.le (norm_nonneg _)) fun x => ?_
  have hh : ‖L (NormedSpace.normalize x)‖ ≤ C * ‖a i ^ N‖ :=
    hst hi (eventually_top.mp ht x)
  calc
    ‖L x‖ = ‖‖x‖ • L (NormedSpace.normalize x)‖ := by
      rw [← map_smul, NormedSpace.norm_smul_normalize]
    _ = ‖L (NormedSpace.normalize x)‖ * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)

theorem values_chain (hA : BoundedCoeff l A) (hB : BoundedCoeff l B)
    (ha : Tendsto a l (𝓝 0)) (hy : ∀ᶠ m in atTop, y m =O[l] a) :
    Agree l a (values (A ⋄ B) y)
      (fun m i => (values A y m i).comp (values B y m i)) := by
  let L := ContinuousLinearMap.compL ℝ X E F
  let C := fun i => L.compFormalMultilinearSeries (A i)
  have he : Close l a (A ⋄ B) (Series.apply C B) := by
    refine Close.of_diag fun i n v => ?_
    rw [chain, Series.diag, Series.apply, Series.diag]
    rfl
  have hh := values_action (bounded_linear L hA) hB ha hy
  rw [values_linear] at hh
  exact (values_close he ha hy).trans hh

theorem values_identity (y : ℕ → ι → X) :
    values (identity ι X E) y = fun _ _ => ContinuousLinearMap.id ℝ E := by
  funext m i
  simp only [values, jet_eq_sum, sum_range_succ', term, identity,
    constFormalMultilinearSeries_apply_succ, _root_.zero_apply, sum_const_zero, zero_add]
  rfl

theorem Agree.comp {f g : ℕ → ι → E →L[ℝ] F} {h : ℕ → ι → X →L[ℝ] E}
    (he : Agree l a f g) (hh : ∀ᶠ m in atTop, h m =O[l] fun _ => (1:ℝ)) :
    Agree l a (fun m i => (f m i).comp (h m i)) (fun m i => (g m i).comp (h m i)) := by
  have hc := he.linear (F := (X →L[ℝ] E) →L[ℝ] X →L[ℝ] F)
    (ContinuousLinearMap.compL ℝ X E F)
  intro N
  filter_upwards [hc N, hh] with m hm hn
  have hv := apply_bound hm hn
  simp only [_root_.sub_apply, mul_one] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
