module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Region

/-!
# The second-order bound next to two spins

Each of the two spins is averaged in a cube which contains neither the other
spin nor any site of the pairs. Both means are bounded by the largest wall
mean, and the square of the smeared pairs is integrable in the free cube.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Stress.Fixed.Construction.Displacement.Fold (leg M)
open Scaling.Thermal.Dose (arm arm_nonneg)
open StatisticalMechanics (move mem_move neighborhood volumeLaw)
open QFTInfra.Field.CorrelationFunction
open Lattice.Bound (Base)
open Functional (mirror)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M' : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K' : Kernel 2} {Δ : ℝ} {m n q ρ : ℕ} {r : ℕ → ℕ}

/-- A common lower bound of all distances in finitely many words. -/
theorem exists_gap {ι κ : Type*} [Finite ι] [Finite κ] {y : ι → κ → Point 2}
    (hy : ∀ e, Function.Injective (y e)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e k k', k ≠ k' → δ ≤ dist (y e k) (y e k') := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ e k k', k ≠ k' → δ ≤ dist (y e k) (y e k') := by
    refine eventually_all.mpr fun e => eventually_all.mpr fun k => eventually_all.mpr fun k' => ?_
    by_cases hk : k = k'
    · exact .of_forall fun _ hn => absurd hk hn
    · filter_upwards [Ioc_mem_nhdsGT (dist_pos.mpr ((hy e).ne hk))] with δ hδ _
      exact hδ.2
  obtain ⟨δ, h₁, h₂⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨δ, h₂, h₁⟩

theorem move_near {r : ℕ} (hr : 0 < r) {x u : Site} (hu : u ∈ move x (box q)) :
    dist (position (mesh r) u) (position (mesh r) x) * r ≤ q := by
  rw [position_dist hr]
  have h : u - x ∈ box q := (mem_move x (u - x)).mp (by rwa [add_sub_cancel])
  exact mem_box_norm.mp h

theorem neighborhood_near {r : ℕ} (hr : 0 < r) {x u : Site}
    (hu : u ∈ neighborhood (move x (box q))) :
    dist (position (mesh r) u) (position (mesh r) x) * r ≤ q + 1 := by
  have h := Finset.map_subset_map.mpr (Critical.Activation.neighborhood_box q)
    (StatisticalMechanics.PhaseDiagram.XY.Current.Packing.neighborhood_move_subset x _ hu)
  have hh := move_near (q := q + 1) hr h
  push_cast at hh
  exact hh

/-- The smeared pairs do not read a cube around a distant point. -/
theorem square_off {i : Fin m → Fin 2} {c : Fin m → Site} {p : Config 2 m} {δ ε : ℝ} {r : ℕ}
    (z : Spacing → Spacing) {D : Finset Site} {y : Point 2}
    (hc : ∀ k, ∀ v ∈ box ρ, dist (position (mesh r) (c k + v)) (p k) ≤ ε)
    (h₁ : ∀ k, δ ≤ dist y (p k)) (h₂ : ∀ k, δ ≤ dist y (mirror (p k)))
    (hD : ∀ u ∈ D, dist (position (mesh r) u) y + ε < δ) :
    DependsOn (smears z r ρ c i ^ 2) {u | u ∉ D} := by
  have hd : sites ρ c ⊆ {u | u ∉ D} := by
    intro w hw hwD
    have hh := hD w hwD
    obtain ⟨k, hk | hk⟩ := sites_near hc hw
    · have := (h₁ k).trans (dist_triangle_left y (p k) (position (mesh r) w))
      linarith
    · have := (h₂ k).trans (dist_triangle_left y (mirror (p k)) (position (mesh r) w))
      linarith
  intro σ τ he
  exact congrArg (· ^ 2) ((smears_support z r ρ c i).mono hd he)

theorem sites_box {c : Fin m → Site} {p : Config 2 m} {ε : ℝ} {r : ℕ} (hr : 0 < r)
    (hc : ∀ k, ∀ v ∈ box ρ, dist (position (mesh r) (c k + v)) (p k) ≤ ε)
    (hn : (‖p‖ + ε) * r ≤ n) : sites ρ c ⊆ (box n : Set Site) := by
  intro w hw
  refine mem_box_position hr (R := ‖p‖ + ε) ?_ hn
  obtain ⟨k, hk | hk⟩ := sites_near hc hw
  · exact (norm_le_norm_add_norm_sub' _ (p k)).trans
      (add_le_add (norm_le_pi_norm p k) (by rwa [← dist_eq_norm]))
  · refine (norm_le_norm_add_norm_sub' _ (mirror (p k))).trans (add_le_add ?_ (by
      rwa [← dist_eq_norm]))
    rw [Functional.mirror_norm]
    exact norm_le_pi_norm p k

theorem spin_head (z : Spacing → Spacing) (r : ℕ) (x : Fin 2 → Site) :
    head z r ![.inl 0, .inl 1] x = (z (mesh r)).val ^ 2 • (leg 0 (x 0) * leg 1 (x 1)) := by
  unfold head
  rw [Fin.prod_univ_two]
  change QFTInfra.LatticeMaximalCorrelation.shift (x 0) (slot z r (.inl 0)) *
    QFTInfra.LatticeMaximalCorrelation.shift (x 1) (slot z r (.inl 1)) = _
  rw [slot_shift, slot_shift, smul_mul_smul_comm, ← sq]

/-- One pair of spins next to the square of the smeared pairs. -/
theorem spin_prediction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M' W K' Δ) (ht : BoundedTwist)
    (hr : Tendsto r atTop atTop) (i : Fin m → Fin 2) {p : Config 2 m} {y : Config 2 2} {δ : ℝ}
    (hδ : 0 < δ) (hy : δ ≤ dist (y 0) (y 1)) (h₁ : ∀ e k, δ ≤ dist (y e) (p k))
    (h₂ : ∀ e k, δ ≤ dist (y e) (mirror (p k))) {x : ℕ → Fin 2 → Site}
    (hx : Tendsto (fun j => position (mesh (r j)) ∘ x j) atTop (𝓝 y)) {κ ε : ℝ} {K N : ℕ}
    (hK : 2 ≤ K) (hε : ε ≤ δ / 8) (hN : ‖y‖ + ‖p‖ + δ + 2 ≤ N) :
    ∃ B : ℝ, ∀ᶠ j in atTop, ∀ c : Fin m → Site, (∀ k, Placed K (r j) ⌊κ * r j⌋₊ (c k) ∧
      ∀ v ∈ box ⌊κ * r j⌋₊, dist (position (mesh (r j)) (c k + v)) (p k) ≤ ε) →
        DependsOn (head z (r j) ![.inl 0, .inl 1] (x j) *
          smears z (r j) ⌊κ * r j⌋₊ c i ^ 2) (box (N * r j) : Set Site) ∧
        prediction (head z (r j) ![.inl 0, .inl 1] (x j) *
          smears z (r j) ⌊κ * r j⌋₊ c i ^ 2) (N * r j) ≤ B := by
  let κ₀ := min (δ / 8) (1 / 2)
  have hκ₀ : 0 < κ₀ := by positivity
  have hκ₁ : κ₀ ≤ δ / 8 := min_le_left _ _
  obtain ⟨D, hD, hd⟩ := arm_unit hν hS h ht hκ₀ (min_le_right _ _)
  obtain ⟨C, hC, hc⟩ := smears_square hν hS h hK m
  have hnear : ∀ᶠ j in atTop, ∀ e, dist (position (mesh (r j)) (x j e)) (y e) ≤ δ / 8 :=
    eventually_all.mpr fun e => ((tendsto_pi_nhds.mp hx) e).eventually
      (Metric.closedBall_mem_nhds _ (by positivity))
  refine ⟨D * C, ?_⟩
  filter_upwards [hr.eventually hd, hr.eventually hc, hnear, hr.eventually_gt_atTop 1,
    (tendsto_natCast_atTop_atTop.comp hr).eventually_ge_atTop (8 / δ)] with j e₁ e₂ e₃ e₄ e₅ c hp
  have hr₀ : 0 < r j := by omega
  have hr' : (1 : ℝ) < r j := by exact_mod_cast e₄
  have hr₁ : 1 ≤ δ / 8 * r j := by
    have := mul_le_mul_of_nonneg_left (show 8 / δ ≤ (r j : ℝ) from e₅)
      (show 0 ≤ δ / 8 by positivity)
    have he : δ / 8 * (8 / δ) = 1 := by field_simp
    rwa [he] at this
  set q := ⌊κ₀ * r j⌋₊ with hq
  have hq' : (q : ℝ) ≤ δ / 8 * r j :=
    (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hκ₁ (by positivity))
  let H : Observable := smears z (r j) ⌊κ * r j⌋₊ c i ^ 2
  have hHc : Continuous H := (smears_continuous z (r j) ⌊κ * r j⌋₊ c i).pow 2
  have hH : IsBoundedObservable H := .of_continuous hHc
  have hpc := fun k => (hp k).2
  have hyn (e : Fin 2) : ‖y e‖ ≤ ‖y‖ := norm_le_pi_norm y e
  have hN₀ : (0 : ℝ) ≤ ‖y‖ + ‖p‖ := by positivity
  have hcube (e : Fin 2) {u : Site} (hu : u ∈ move (x j e) (box q)) :
      dist (position (mesh (r j)) u) (y e) ≤ δ / 4 := by
    have h₃ := le_of_mul_le_mul_right ((move_near hr₀ hu).trans hq') (by linarith)
    linarith [dist_triangle (position (mesh (r j)) u) (position (mesh (r j)) (x j e)) (y e),
      e₃ e]
  have hin (e : Fin 2) : move (x j e) (box q) ⊆ box (N * r j - 1) := by
    intro u hu
    refine mem_box_position hr₀ (R := ‖y‖ + δ / 4) ?_ ?_
    · exact (norm_le_norm_add_norm_sub' _ (y e)).trans
        (add_le_add (hyn e) (by rw [← dist_eq_norm]; exact hcube e hu))
    · have hn : 1 ≤ N * r j := by
        have : (1 : ℝ) ≤ N := by linarith
        have : 1 ≤ N := by exact_mod_cast this
        nlinarith
      rw [Nat.cast_sub hn]
      push_cast
      have := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ r j by linarith)
      nlinarith [norm_nonneg p]
  have hoff (e : Fin 2) : DependsOn H {u | u ∉ move (x j e) (box q)} :=
    square_off z hpc (h₁ e) (h₂ e) fun u hu => by linarith [hcube e hu]
  have hdis : Disjoint (neighborhood (move (x j 0) (box q))) (move (x j 1) (box q)) := by
    refine Finset.disjoint_left.mpr fun u hu hu' => ?_
    have h₃ := neighborhood_near hr₀ hu
    have h₄ : dist (position (mesh (r j)) u) (position (mesh (r j)) (x j 0)) ≤ δ / 4 := by
      refine le_of_mul_le_mul_right (h₃.trans ?_) (show (0 : ℝ) < r j by linarith)
      linarith
    have h₅ := hcube 1 hu'
    have h₆ := dist_triangle_left (y 0) (y 1) (position (mesh (r j)) u)
    have h₇ := dist_triangle (position (mesh (r j)) u) (position (mesh (r j)) (x j 0)) (y 0)
    linarith [e₃ 0]
  have hsite : sites ⌊κ * r j⌋₊ c ⊆ (box (N * r j) : Set Site) := sites_box hr₀ hpc (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg y]) (by linarith))
  have hsub := Critical.Cut.box_subset (Nat.sub_le (N * r j) 1)
  have hself (e : Fin 2) : x j e ∈ box (N * r j) :=
    hsub (hin e (Stress.Fixed.Shell.Arm.center (x j e) q))
  have hpr := prediction_spins (hin 0) (hin 1) hdis (by
    have : 1 ≤ N * r j := by
      have : (1 : ℝ) ≤ N := by linarith
      have : 1 ≤ N := by exact_mod_cast this
      nlinarith
    omega) hH (hoff 0) (hoff 1) 0 1
  have hint : (∫ σ, |H σ| ∂(freeCube (N * r j)).toMeasure) ≤ C := by
    have he : ∀ σ, |H σ| = smears z (r j) ⌊κ * r j⌋₊ c i σ ^ 2 := fun σ =>
      abs_of_nonneg (sq_nonneg _)
    simp only [he]
    refine e₂ _ c i (box (4 * (N * r j))) (fun k => (hp k).1) fun k b v hv => ?_
    exact Critical.Cut.box_subset (by omega) (hsite ⟨k, b, v, hv, rfl⟩)
  have hz : 0 < (z (mesh (r j))).val := (z (mesh (r j))).property
  rw [spin_head]
  constructor
  · intro σ τ he
    have hH' : H σ = H τ := congrArg (· ^ 2)
      ((smears_support z (r j) ⌊κ * r j⌋₊ c i).mono hsite he)
    change (z (mesh (r j))).val ^ 2 * ((σ (x j 0)).val 0 * (σ (x j 1)).val 1) * H σ =
      (z (mesh (r j))).val ^ 2 * ((τ (x j 0)).val 0 * (τ (x j 1)).val 1) * H τ
    rw [he _ (hself 0), he _ (hself 1), hH']
  · rw [smul_mul_assoc, prediction_smul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (z (mesh (r j))).val ^ 2 * (arm betaChi (box q) 0 ^ 2 * C) :=
        mul_le_mul_of_nonneg_left (hpr.trans (mul_le_mul_of_nonneg_left hint (sq_nonneg _)))
          (by positivity)
      _ = (z (mesh (r j))).val ^ 2 * arm betaChi (box q) 0 ^ 2 * C := by ring
      _ ≤ D * C := mul_le_mul_of_nonneg_right e₁ hC.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap
end
