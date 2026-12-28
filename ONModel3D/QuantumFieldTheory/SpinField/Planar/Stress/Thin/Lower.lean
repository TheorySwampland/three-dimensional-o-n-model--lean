module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Density

/-! # The aligned excess joint density dominates the cross response -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin


open MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open StatisticalMechanics.LayerBridge LayerBridge.Twist Filter Angle
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s r : ℕ} {i j c d : Site}
  {Ω S T : Finset Site} {C : ℝ}

private theorem response_ratio {P A q : ℝ} (hp : 0 < P) (hq : 0 ≤ q) (hu : q ≤ C)
    (h : q * P ≤ (2 + q) * (A-P)) : q ≤ (2 + C) * (A/P - 1) := by
  have hn := nonneg_of_mul_nonneg_right ((mul_nonneg hq hp.le).trans h)
    (by positivity : 0 < 2 + q)
  rw [div_sub_one hp.ne',← mul_div_assoc,le_div_iff₀ hp]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hn)

theorem cross_le_ratio (hd : Disjoint S T) (h : UniformCross Ω S T C)
    (t : ℝ) (ht : 0 < t) :
    latticeCross Ω (supported Ω S t) (supported Ω T t) ≤
      (2+C) * (Field.p Ω (S∪T) / (Field.p Ω S * Field.p Ω T) - 1) := by
  have hp (A : Finset Site) : 0 < Field.p Ω A :=
    marginal_pos _ (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) _
  exact response_ratio (mul_pos (hp S) (hp T)) (supported_response_nonneg _ _ _ ht.le)
    (h t ht) (Tube.cross_lower hd h t ht)

theorem uniformCross_covariance (hν : IsFreeBoundaryState betaChi ν)
    (hs : 1 ≤ s) (hr : 1 ≤ r) (hi : S ⊆ move c (box s)) (hj : T ⊆ move d (box r))
    (hd : Disjoint (outer s c) (outer r d)) (h : ∀ m, UniformCross (box m) S T C) (Ω : Finset Site) :
    UniformCross Ω S T ((2+C) * covariance (pin ν s c S 1) (pin ν r d T 1) ν.toMeasure) := by
  have hd' := Field.pair_disjoint hi hj hd
  intro t ht
  rw [covariance_pin]
  apply ge_of_tendsto (((tendsto_pair hν hs hr hi hj hd).sub_const 1).const_mul (2+C))
  filter_upwards [eventually_subset_box Ω] with m hm
  refine le_trans ?_ (cross_le_ratio hd' (h m) t ht)
  exact latticeCross_mono hm (supported_nonneg _ _ ht.le) (supported_nonneg _ _ ht.le)
    (supported_nonneg _ _ ht.le) (supported_nonneg _ _ ht.le)
    (supported_disjoint t (fun _ hx => Finset.disjoint_left.mp hd' hx))
    (fun _ => le_rfl) (fun _ => le_rfl)

/-- A common constant for all pairs of blocks, possibly at different radii. -/
theorem uniformCross_covariance_of_twist (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ {s r : ℕ} {c d : Site} {S T : Finset Site},
      1 ≤ s → 1 ≤ r → S ⊆ move c (box s) → T ⊆ move d (box r) →
        12 * ((s:ℝ) + r) ≤ dist c d → ∀ Ω, UniformCross Ω S T
          (K * covariance (pin ν s c S 1) (pin ν r d T 1) ν.toMeasure) := by
  obtain ⟨A,hA,hu⟩ := uniformCross_of_boundedTwist ht
  refine ⟨2+A, by positivity, ?_⟩
  intro s r c d S T hs hr hS hT hd Ω
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  refine uniformCross_covariance hν hs hr hS hT (outer_disjoint (by linarith)) ?_ Ω
  intro m
  apply hu s hs c
  · intro x hx
    have h := Critical.mem_box_norm.mp (mem_move_iff.mp (hS hx))
    linarith
  · intro x hx
    have h := Critical.mem_box_norm.mp (mem_move_iff.mp (hT hx))
    have hl := dist_triangle c x d
    rw [dist_comm c x,dist_eq_norm x c,dist_eq_norm x d] at hl
    linarith

theorem pair_decay (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → ∀ i : Site, |D ν s i| ≤ C / (1 + ‖i‖) := by
  obtain ⟨B,hB,hb⟩ := pin_bound hν ht
  exact ⟨100*B^2, by positivity, fun _ hs => pair_decay_of_bound hν hb hs⟩

private theorem centers_far (hs : 1 ≤ s) (hij : i ≠ j) :
    12 * ((s:ℝ) + s) ≤ dist (center s i) (center s j) := by
  rw [dist_center]
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  nlinarith only [hs',mul_le_mul_of_nonneg_left (dist_one_of_ne hij) (Nat.cast_nonneg (α := ℝ) s)]

theorem D_nonneg (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : 1 ≤ s) (i : Site) : 0 ≤ D ν s i := by
  rw [D_covariance]
  by_cases hi : 0 = i
  · rw [← hi,covariance_self (H_local ν s 0).measurable.aemeasurable]
    exact variance_nonneg _ _
  obtain ⟨K,hK,hcross⟩ := uniformCross_covariance_of_twist hν ht
  have hu := hcross hs hs (S := block s 0) (T := block s i) (by exact le_rfl)
    (by exact le_rfl) (centers_far hs hi) ∅ 1 one_pos
  exact nonneg_of_mul_nonneg_right
    ((supported_response_nonneg _ _ _ zero_le_one).trans hu) hK

theorem pair_uniformCross (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → ∀ i j : Site, i ≠ j →
      ∀ Ω, UniformCross Ω (block s i) (block s j) (C / (1 + ‖i-j‖)) := by
  obtain ⟨K,hK,hcross⟩ := uniformCross_covariance_of_twist hν ht
  obtain ⟨B,hB,hb⟩ := pin_bound hν ht
  refine ⟨K * (100*B^2), by positivity,?_⟩
  intro s hs i j hij Ω t ht'
  have hu := hcross hs hs (S := block s i) (T := block s j) (by exact le_rfl)
    (by exact le_rfl) (centers_far hs hij) Ω t ht'
  rw [mul_div_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (H_covariance_le hν hb hs i j)) hK.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
