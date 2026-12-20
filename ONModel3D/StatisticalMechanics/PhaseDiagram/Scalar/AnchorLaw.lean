module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Anchor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Triple
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Vanish

/-! Three translated red bridges determine a middle bridge, scalar-phase §5.3.
The pair of other anchors translates into the doubled box. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory
open scoped Topology

private theorem shift_sum_le {l : ℕ} {z : Site} (hz : z ∈ box l) (f : Site → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ box l, f (x-z)) ≤ ∑ x ∈ box (2*l), f x := by
  have hi : Function.Injective (fun x : Site => x-z) := fun _ _ h => sub_left_inj.mp h
  have hsub : (box l).image (fun x => x-z) ⊆ box (2*l) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [Pressure.box_mem_iff]
    intro j
    have hx' := (Pressure.box_mem_iff _ _).mp hx j
    have hz' := (Pressure.box_mem_iff _ _).mp hz j
    rw [Pi.sub_apply]
    omega
  calc
    _ = ∑ y ∈ (box l).image (fun x => x-z), f y := (Finset.sum_image hi.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf _

private theorem move_origin (z : Site) (i : Fin 3) : moveEdge z (0,i) = (z,i) := by
  change (z + 0, i) = (z, i)
  rw [add_zero]

theorem across_real (μ : Measure Net) (ht : ∀ z, MeasurePreserving (shiftNet z) μ μ)
    (i : Fin 3) (z x y : Site) :
    μ.real (Across (z,i) x y) = μ.real (Across (0,i) (x-z) (y-z)) := by
  have h := (ht z).measureReal_preimage
    (measurableSet_across (0,i) (x-z) (y-z)).nullMeasurableSet
  rw [across_shift, move_origin, add_comm z (x-z), add_comm z (y-z),
    sub_add_cancel, sub_add_cancel] at h
  exact h

theorem anchor_null (μ : Measure Net) [IsProbabilityMeasure μ]
    (ht : ∀ z, MeasurePreserving (shiftNet z) μ μ)
    (hn : ∀ᵐ ω ∂μ, (∀ x y, InfiniteAt (network ω) x → InfiniteAt (network ω) y →
      (network ω).Reachable x y) ∧
      (∀ F : Finset (Sym2 Site), ¬ ∃ u : Fin 3 → Site,
        (∀ k, InfiniteAt ((network ω).deleteEdges (F : Set _)) (u k)) ∧
        ∀ k l, k ≠ l → ¬ ((network ω).deleteEdges (F : Set _)).Reachable (u k) (u l)))
    (i : Fin 3)
    (h : Tendsto (fun l => average l (fun x y => μ.real (Across (0,i) x y))) atTop (𝓝 0)) :
    μ (Red (0,i)) = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  refine triple_zero μ (fun z => Red (z,i)) (fun z x y => Across (z,i) x y)
    (fun z => measurableSet_red _) (fun z x y => measurableSet_across _ x y) ?_ ?_ h ?_
  · intro z
    rw [← move_origin z i, ← red_shift]
    exact (ht z).measureReal_preimage (measurableSet_red _).nullMeasurableSet
  · filter_upwards [hn] with ω hω
    intro x y z hxy hxz hyz hx hy hz
    have hne (a b : Site) (hab : a ≠ b) : s(a,target (a,i)) ≠ s(b,target (b,i)) :=
      symEdge_injective.ne (show (a,i) ≠ (b,i) from fun he => hab (congrArg Prod.fst he))
    rcases hx.2.2.middle hy.2.2 hz.2.2 (hne x y hxy) (hne y z hyz) (hne z x hxz.symm)
      hω.1 hω.2 with ha | ha | ha
    · exact Or.inl ⟨hz, hω.1 x y hx.2.2.infinite hy.2.2.infinite, ha⟩
    · exact Or.inr (Or.inl ⟨hx, hω.1 y z hy.2.2.infinite hz.2.2.infinite, ha⟩)
    · exact Or.inr (Or.inr ⟨hy, hω.1 z x hz.2.2.infinite hx.2.2.infinite, ha⟩)
  · intro l
    have hk : ((box (2*l)).card:ℝ)^2 ≠ 0 := by rw [Pressure.box_card]; positivity
    calc
      _ ≤ ∑ _z ∈ box l, ∑ x ∈ box (2*l), ∑ y ∈ box (2*l), μ.real (Across (0,i) x y) := by
        refine Finset.sum_le_sum fun z hz => ?_
        simp only [across_real μ ht i z]
        apply le_trans _ (shift_sum_le hz (fun x => ∑ y ∈ box (2*l), μ.real (Across (0,i) x y))
          (fun _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg))
        exact Finset.sum_le_sum fun x _ => shift_sum_le hz
          (fun y => μ.real (Across (0,i) (x-z) y)) (fun _ => measureReal_nonneg)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc, average, mul_div_cancel₀ _ hk]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
