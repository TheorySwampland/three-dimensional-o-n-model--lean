module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Choice

/-! A fixed separated word admits a common positive physical radius for
all its child cubes, uniformly across the realizing meshes. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample

open Critical Filter StatisticalMechanics Stress Stress.Fixed.Construction
open scoped Topology

variable {R a₁ b₁ : ℝ}

/-- The fourfold child boxes eventually lie in the strict parent interior. -/
theorem word_boxes (hR : 0 < R) (hb : b₁ < R) (w : Label a₁ b₁) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ {a : ℕ → Spacing} {r : ℕ → ℕ}, Vanishing a →
        Tendsto (fun n => (a n).val * (r n : ℝ)) atTop (𝓝 R) →
        ∀ᶠ n in atTop,
          let q := ⌊θ * (a n).val⁻¹⌋₊
          0 < r n ∧ 1 ≤ q ∧
            (∀ i ∈ (Finset.univ : Finset (Fin w.val.length)),
              move (sites (a n) w.val i) (box (4 * q)) ⊆ box (r n - 1)) ∧
            ((Finset.univ : Finset (Fin w.val.length)) : Set (Fin w.val.length)).PairwiseDisjoint
              (fun i => move (sites (a n) w.val i) (box (4 * q))) := by
  have hzero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hinside : ∀ᶠ t : ℝ in 𝓝[>] 0, b₁ + 4 * t < R := by
    have ht := (hzero.const_mul (4 : ℝ)).const_add b₁
    exact ht.eventually_lt_const (by simpa using hb)
  have hsep : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j →
      16 * t < dist (w.val.point i) (w.val.point j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hd : 0 < dist (w.val.point i) (w.val.point j) :=
      dist_pos.mpr (w.val.distinct.ne hij)
    exact ((hzero.const_mul (16 : ℝ)).eventually_lt_const (by simpa using hd)).mono
      fun _ ht _ => ht
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨θ, hθ, hθR, hθd⟩ := (hpos.and (hinside.and hsep)).exists
  refine ⟨θ, hθ, fun {a r} ha hr => ?_⟩
  let q (n : ℕ) := ⌊θ * (a n).val⁻¹⌋₊
  have hq : Tendsto q atTop atTop ∧
      Tendsto (fun n => (a n).val * (q n : ℝ)) atTop (𝓝 θ) := floor_radius ha hθ
  have hround := Equator.Magnetic.rounded_limit ha
    (Y := fun _ => w.val.point) tendsto_const_nhds
  have hlimit (i : Fin w.val.length) :
      Tendsto (fun n => position (a n) (sites (a n) w.val i)) atTop (𝓝 (w.val.point i)) :=
    tendsto_pi_nhds.mp hround i
  have hfit : ∀ᶠ n in atTop, ∀ i : Fin w.val.length,
      ‖position (a n) (sites (a n) w.val i)‖ + 4 * ((a n).val * (q n : ℝ)) + (a n).val
        < (a n).val * (r n : ℝ) := by
    refine eventually_all.mpr fun i => ?_
    have ht := ((hlimit i).norm.add (hq.2.const_mul (4 : ℝ))).add ha
    have hi := (Collision.norm_le_radius (w.val.point i)).trans_lt (w.property i).2
    exact ht.eventually_lt hr (by simpa using (add_lt_add_of_lt_of_le hi (le_rfl (a := 4 * θ))).trans hθR)
  have hfar : ∀ᶠ n in atTop, ∀ i j : Fin w.val.length, i ≠ j →
      16 * ((a n).val * (q n : ℝ)) <
        dist (position (a n) (sites (a n) w.val i)) (position (a n) (sites (a n) w.val j)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    exact ((hq.2.const_mul (16 : ℝ)).eventually_lt ((hlimit i).dist (hlimit j))
      (hθd i j hij)).mono fun _ h _ => h
  filter_upwards [hr.eventually_const_lt hR, tendsto_atTop.mp hq.1 1, hfit, hfar]
    with n hnr hnq hnf hnd
  have hp : 0 < r n := Nat.pos_of_ne_zero fun he => by simp [he] at hnr
  refine ⟨hp, hnq, ?_, ?_⟩
  · intro i _ x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    have hu' := mem_box_norm.mp hu
    have hl := Current.Lattice.Layer.norm_position (a n) (sites (a n) w.val i)
    have ht : ‖sites (a n) w.val i‖ + (4 * (q n : ℝ)) + 1 < (r n : ℝ) := by
      apply (mul_lt_mul_iff_right₀ (a n).property).mp
      calc
        _ ≤ ‖position (a n) (sites (a n) w.val i)‖ +
            4 * ((a n).val * (q n : ℝ)) + (a n).val := by nlinarith only [hl]
        _ < _ := by simpa only [mul_comm (r n : ℝ)] using hnf i
    change sites (a n) w.val i + u ∈ box (r n - 1)
    apply mem_box_norm.mpr
    rw [Nat.cast_sub hp, Nat.cast_one]
    refine (norm_add_le _ _).trans ?_
    push_cast at hu'
    linarith
  · have ha : Apart (sites (a n) w.val) (q n) := by
      intro i j hij
      apply (mul_lt_mul_iff_right₀ (a n).property).mp
      calc
        _ = 16 * ((a n).val * (q n : ℝ)) := by ring
        _ < dist (position (a n) (sites (a n) w.val i))
            (position (a n) (sites (a n) w.val j)) := hnd i j hij
        _ ≤ _ := dist_position_le _ _ _
    exact fun _ _ _ _ hij => WallGate.apart_disjoint ha hij

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample
