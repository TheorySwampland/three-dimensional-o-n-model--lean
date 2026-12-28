module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Diagonal
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap

/-!
# Disjoint endpoint cubes

Fix the physical word before taking a mesh limit. Each point has a
cube whose physical radius stays bounded below. All the cubes remain
in the designated open region and their closed lattice walls are disjoint.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Endpoint

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

open StatisticalMechanics

variable {m r : ℕ} {x : Config 2 m} {U : Set (Point 2)} {t : ℝ}

structure Layout (u : Fin m → Site) (r : ℕ) (S : Set Site) : Prop where
  pos : 0 < r
  separate : Pairwise fun i j => Disjoint (move (u i) (box r)) (move (u j) (box r))
  support : ∀ i, (move (u i) (box r) : Set Site) ⊆ S

def centers (p : ℕ+) (x : Config 2 m) : Fin m → Site := Stencil.site (inverseWidth p) ∘ x

theorem mesh_limit : Tendsto (fun p : ℕ+ => (inverseWidth p).val) atTop (𝓝 0) := by
  simpa only [inverseWidth, ratioMesh, one_mul] using
    ratioMesh_vanishing (⟨1, one_pos⟩ : Spacing)

theorem centers_limit (x : Config 2 m) :
    Tendsto (fun p => position (inverseWidth p) ∘ centers p x) atTop (𝓝 x) :=
  Stencil.tendsto_config mesh_limit tendsto_const_nhds

private theorem choose_radius (hx : Function.Injective x) (ho : IsOpen U) (hu : ∀ i, x i ∈ U) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      (∀ i j, i ≠ j → 4 * t < dist (x i) (x j)) ∧
      ∀ i, Metric.ball (x i) (2 * t) ⊆ U := by
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim (c : ℝ) : Tendsto (fun t : ℝ => c * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using h0.const_mul c
  have hd : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 4 * t < dist (x i) (x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    exact ((hlim 4).eventually_lt_const (dist_pos.mpr (hx.ne hij))).mono fun _ h _ => h
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, Metric.ball (x i) (2 * t) ⊆ U := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp ho _ (hu i)
    exact ((hlim 2).eventually_le_const hε).mono fun _ h => (Metric.ball_subset_ball h).trans he
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (hp.and ((h0.eventually_le_const one_pos).and (hd.and hs))).exists

/-- Integer rounding of the common physical radius. -/
def steps (t : ℝ) (p : ℕ+) : ℕ := ⌊t * (p.val : ℝ)⌋₊

theorem steps_upper (ht : 0 < t) (p : ℕ+) :
    (inverseWidth p).val * (steps t p : ℝ) ≤ t := by
  change (p.val : ℝ)⁻¹ * _ ≤ t
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr p.pos), mul_comm]
  exact Nat.floor_le (by positivity)

theorem steps_limit (ht : 0 < t) :
    Tendsto (fun p => (inverseWidth p).val * (steps t p : ℝ)) atTop (𝓝 t) := by
  refine ((tendsto_nat_floor_mul_div_atTop ht.le).comp
    (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)).congr ?_
  intro p
  simp only [Function.comp_apply, div_eq_inv_mul, inverseWidth, steps]

theorem steps_pos (ht : 0 < t) : ∀ᶠ p in atTop, 0 < steps t p := by
  filter_upwards [(steps_limit ht).eventually_const_lt ht] with p hp
  exact Nat.cast_pos.mp (pos_of_mul_pos_right hp (inverseWidth p).property.le)

private theorem ball_of_move (ht : 0 < t) {p : ℕ+} {i : Fin m}
    (hp : dist (position (inverseWidth p) (centers p x i)) (x i) < t)
    {v : Site} (hv : v ∈ move (centers p x i) (box (steps t p))) :
    position (inverseWidth p) v ∈ Metric.ball (x i) (2 * t) := by
  have hv' : v - centers p x i ∈ box (steps t p) := by
    simpa using (mem_move (Λ := box (steps t p)) (centers p x i) (v - centers p x i)).mp
      (by simpa using hv)
  have hd : dist (position (inverseWidth p) v) (position (inverseWidth p) (centers p x i)) ≤ t :=
    (dist_sample_site _ _ _).trans_le
      ((mul_le_mul_of_nonneg_left (by rw [dist_eq_norm]; exact mem_box_norm.mp hv')
        (inverseWidth p).property.le).trans (steps_upper ht p))
  rw [Metric.mem_ball, two_mul]
  exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt hd hp)

theorem exists_layout (hx : Function.Injective x) (ho : IsOpen U) (hu : ∀ i, x i ∈ U) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ᶠ p in atTop,
      Layout (centers p x) (steps t p) (position (inverseWidth p) ⁻¹' U) := by
  obtain ⟨t, ht, ht', hd, hs⟩ := choose_radius hx ho hu
  refine ⟨t, ht, ht', ?_⟩
  have hc : ∀ᶠ p in atTop, ∀ i, dist (position (inverseWidth p) (centers p x i)) (x i) < t :=
    eventually_all.mpr fun i => Metric.tendsto_nhds.mp
      (tendsto_pi_nhds.mp (centers_limit x) i) _ ht
  filter_upwards [hc, steps_pos ht] with p hp hr
  refine ⟨hr, ?_, fun i _ hv => hs i (ball_of_move ht (hp i) hv)⟩
  intro i j hij
  refine Finset.disjoint_left.mpr fun v hi hj => ?_
  have ha := Metric.mem_ball.mp (ball_of_move ht (hp i) hi)
  have hb := Metric.mem_ball.mp (ball_of_move ht (hp j) hj)
  rw [dist_comm] at ha
  exact (hd i j hij).not_ge ((dist_triangle _ _ _).trans
    ((add_le_add ha.le hb.le).trans_eq (by ring)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Endpoint
end
