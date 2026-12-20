module

public import ONModel3D.StatisticalMechanics.LayerBridge.Score
public import ONModel3D.StatisticalMechanics.LayerBridge.PowerCut
public import ONModel3D.StatisticalMechanics.LayerBridge.Rim

/-! Approximation of the finite-section logarithm by a sum over square
tiles, ising-ii/lateral.md, lines 46–55. Each tile is removed once and
its error is charged to its own rim. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open MeasureTheory LayerChain Prism

variable {N : ℕ+} {β : ℝ}

theorem logPower_empty (hβ : 0 ≤ β) (r : ℕ) (σ τ : SpinConfiguration N) :
    logPower ∅ hβ r σ τ = 0 := by
  have ht (x y : Pattern N ∅) : (spin N ∅ hβ).T x y = 1 := by
    rw [spin_T, kernel_apply]
    simp [endWeight, weight, incidentBonds]
  have he (x y : Pattern N ∅) : power (spin N ∅ hβ) r x y = 1 := by
    induction r generalizing y with
    | zero => rw [power_zero, ht]
    | succ r ih => simp only [power_succ, Transfer.evolve_apply, ht, ih, one_mul,
        integral_const, probReal_univ, one_smul]
  rw [logPower, he, Real.log_one]

theorem logPower_cut (hβ : 0 ≤ β) {S B J : Finset Site} (h : S ⊆ B)
    (hJ : ∀ x ∈ neighborhood S, x ∈ B → x ∉ S → x ∈ J)
    (r : ℕ) (σ τ : SpinConfiguration N) :
    |logPower B hβ r σ τ - (logPower S hβ r σ τ + logPower (B \ S) hβ r σ τ)| ≤
      (r+1:ℝ) * (6 * |β| * J.card) :=
  log_power_cut hβ h hJ r (fun i => σ i.val) (fun i => τ i.val)

theorem logPower_tile_subset (k : Fin 3) (b m : ℕ) (hβ : 0 ≤ β) (r : ℕ)
    (σ τ : SpinConfiguration N) {I : Finset Site} (hI : I ⊆ centers k b m) :
    |logPower (I.biUnion fun x => move x (face k b)) hβ r σ τ -
      (∑ x ∈ I, logPower (move x (face k b)) hβ r σ τ)| ≤
      (I.card : ℝ) * ((r+1:ℝ) * (6 * |β| * rim k b)) := by
  induction I using Finset.induction_on with
  | empty => simp [logPower_empty]
  | @insert x I hx ih =>
    have hxc := hI (Finset.mem_insert_self x I)
    have hc : I ⊆ centers k b m := fun _ hy => hI (Finset.mem_insert_of_mem hy)
    let S := move x (face k b)
    let D := I.biUnion fun y => move y (face k b)
    have hd : Disjoint S D := by
      refine Finset.disjoint_left.mpr fun z hz hz' => ?_
      obtain ⟨y, hy, he⟩ := Finset.mem_biUnion.mp hz'
      exact Finset.disjoint_left.mp
        (tile_disjoint k b m x hxc y (hc hy) (fun hxy => hx (hxy.symm ▸ hy))) hz he
    have hu : S ∪ D ⊆ face k (radius b m) := by
      refine Finset.union_subset (tile_subset k b m hxc) ?_
      intro z hz
      obtain ⟨y, hy, he⟩ := Finset.mem_biUnion.mp hz
      exact tile_subset k b m (hc hy) he
    have hh := logPower_cut hβ (Finset.subset_union_left (s₁ := S) (s₂ := D))
      (tile_exterior (center_flat k b m x hxc) b
        (fun z hz => face_flat k (radius b m) z (hu hz))) r σ τ
    rw [Finset.union_sdiff_cancel_left hd,
      show (move x (face k (b+1) \ face k b)).card = (face k (b+1) \ face k b).card from
        Finset.card_map _] at hh
    rw [Finset.biUnion_insert, Finset.sum_insert hx, Finset.card_insert_of_notMem hx,
      Nat.cast_add, Nat.cast_one, add_comm (I.card : ℝ), add_mul, one_mul]
    refine (abs_sub_le _ (logPower S hβ r σ τ + logPower D hβ r σ τ) _).trans ?_
    rw [add_sub_add_left_eq_sub]
    exact add_le_add hh (ih hc)

theorem logPower_tile (k : Fin 3) (b m : ℕ) (hβ : 0 ≤ β) (r : ℕ)
    (σ τ : SpinConfiguration N) :
    |logPower (face k (radius b m)) hβ r σ τ -
      (∑ x ∈ centers k b m, logPower (move x (face k b)) hβ r σ τ)| ≤
      ((centers k b m).card : ℝ) * ((r+1:ℝ) * (6 * |β| * rim k b)) := by
  rw [← tile_cover k b m]
  exact logPower_tile_subset k b m hβ r σ τ (Finset.Subset.refl _)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
