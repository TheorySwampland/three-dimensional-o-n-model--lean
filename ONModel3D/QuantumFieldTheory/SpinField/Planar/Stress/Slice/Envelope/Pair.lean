module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope.Region

/-! # Simultaneous approach of several magnetic legs to the center -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open QFTInfra.Foundation MeasureTheory

open Insertion Metric TwoPointRow

variable {n : ℕ} {p : ℝ} {K : Set (Config 2 (n+1))}

/-- Each designated spectator at distance at most `t i` from the center
contributes a factor `(t i)^(3-p)`. No separation between the spectators
themselves or between the displaced endpoints is required. -/
theorem twoVertex_cluster_bound (hp : 0 < p) (hp' : p < 3) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Point 2) (s : Finset (Fin n)) (t : Fin n → ℝ),
      (∀ i ∈ s, 0 < t i) → ∀ E ⊆ K, (∀ z ∈ E, ∀ i ∈ s, ‖Fin.tail z i - z 0‖ ≤ t i) →
        (∫ z in E, product p v z) ≤ C * ∏ i ∈ s, (t i)^(3-p) := by
  obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
  let L := closedBall (0 : Point 2) R
  have hL : volume L ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  let ρ : Measure (Point 2) := volume.restrict L
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr hL
  obtain ⟨D, hD, hd⟩ := window_bound hp hp' n hL
  let C := max 1 (ρ.real Set.univ * D^n)
  refine ⟨C, one_pos.trans_le (le_max_left _ _), fun v s t ht E hE hz => ?_⟩
  let A : Fin n → Set (Point 2 × Point 2) := fun i =>
    if i ∈ s then {u | ‖u.2 - u.1‖ ≤ t i} else Set.univ
  have hA (i : Fin n) : MeasurableSet (A i) := by
    unfold A
    split
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact MeasurableSet.univ
  let B := fun i => D * if i ∈ s then (t i)^(3-p) else 1
  have hB (i : Fin n) : 0 ≤ B i := by
    unfold B
    split
    · exact mul_nonneg hD.le (Real.rpow_nonneg (ht i ‹_›).le _)
    · positivity
  have hc : OrderedControl (p/2) ρ (rowCost (p/2) 1 L) :=
    rowControl (half_pos hp) (by linarith) hL one_pos
  have hb := region_bound hp hc v (le_refl n) A hA B hB
  have hrow (i : Fin n) (x : Point 2) (k : ℕ) (hk : k ≤ n) (y : Config 2 k) :
      (∫ u in {w | (x, w) ∈ A i}, row p v x y u ∂ρ) ≤ B i := by
    by_cases hi : i ∈ s
    · have ha : {w | (x, w) ∈ A i} = closedBall x (t i) := by
        ext u
        simp [A, hi, mem_closedBall, dist_eq_norm]
      rw [ha]
      simpa only [B, hi, ite_true] using (hd v x k hk y).2 _ (ht i hi)
    · simpa [A, B, hi, ρ] using (hd v x k hk y).1
  specialize hb hrow
  have he : (volume : Measure (Config 2 (n+1))).restrict (Set.univ.pi fun _ => L) =
      Measure.pi (fun _ => ρ) :=
    Measure.restrict_pi_pi (fun _ : Fin (n+1) => (volume : Measure (Point 2))) (fun _ => L)
  have hsub : E ⊆ Set.univ.pi (fun _ : Fin (n+1) => L) := by
    intro z h i _
    rw [show L = closedBall (0 : Point 2) R from rfl, mem_closedBall, dist_zero_right]
    exact (norm_le_pi_norm z i).trans (hR z (hE h))
  have hsub' : E ⊆ region A := by
    intro z h i
    by_cases hi : i ∈ s
    · simpa [A, hi] using hz z h i hi
    · simp [A, hi]
  have hm : volume.restrict E ≤ (Measure.pi (fun _ => ρ)).restrict (region A) := by
    rw [← he, Measure.restrict_restrict (measurableSet_region hA)]
    exact Measure.restrict_mono (Set.subset_inter hsub' hsub) le_rfl
  have hu := integral_mono_measure hm (ae_of_all _ (product_nonneg p v))
    ((product_integrable hp hc v n).mono_measure Measure.restrict_le_self)
  refine hu.trans (hb.trans ?_)
  have hpow : (∏ i, B i) = D^n * ∏ i ∈ s, (t i)^(3-p) := by
    simp only [B, Finset.prod_mul_distrib, Fin.prod_const, ← Finset.prod_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Finset.prod_nonneg fun i hi => Real.rpow_nonneg (ht i hi).le _)

/-- Two distinct nearby legs give the strict gain `t^(6-2*p)`. -/
theorem twoVertex_pair_bound (hp : 0 < p) (hp' : p < 3) (hK : IsCompact K)
    {i j : Fin n} (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Point 2, ∀ t : ℝ, 0 < t →
      (∫ z in {z ∈ K | ‖Fin.tail z i - z 0‖ ≤ t ∧ ‖Fin.tail z j - z 0‖ ≤ t},
        product p v z) ≤ C * t^(6-2*p) := by
  obtain ⟨C, hC, hb⟩ := twoVertex_cluster_bound hp hp' hK
  refine ⟨C, hC, fun v t ht => ?_⟩
  have he : (∏ _ ∈ ({i, j} : Finset (Fin n)), t^(3-p)) = t^(6-2*p) := by
    rw [Finset.prod_pair hij, ← Real.rpow_add ht, show 3-p+(3-p) = 6-2*p by ring]
  rw [← he]
  refine hb v {i,j} (fun _ => t) (fun _ _ => ht) _ (fun _ h => h.1) ?_
  intro z hz k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact hz.2.1
  · exact hz.2.2


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
