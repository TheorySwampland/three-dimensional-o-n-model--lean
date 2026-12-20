module

public import ONModel3D.Definition
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import ONModel3D.StatisticalMechanics.Cylinder
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Algebra.Ring.Periodic

/-! Area growth of a two-dimensional translation orbit in a cubic box,
os/vector/surface.md, lines 88–96. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter PhaseDiagram.Pressure
open scoped Topology

variable {a b : Site} {F : Site → ℝ}

private theorem orbit_bound (h : LinearIndependent ℤ ![a, b])
    (ha : Function.Periodic F a) (hb : Function.Periodic F b)
    {R : ℕ} (haR : a ∈ box R) (hbR : b ∈ box R) (n : ℕ) :
    (n : ℝ)^2 * F 0 ^ 2 ≤ ∑ x ∈ box ((R + R) * n), F x ^ 2 := by
  let u (p : Fin n × Fin n) : Site := p.1.val • a + p.2.val • b
  have hu : Function.Injective u := by
    intro p q hpq
    have he : (p.1.val : ℤ) • a + (p.2.val : ℤ) • b =
        (q.1.val : ℤ) • a + (q.2.val : ℤ) • b := by
      simpa only [natCast_zsmul] using hpq
    obtain ⟨h₁, h₂⟩ := h.eq_of_pair he
    exact Prod.ext (Fin.ext (Int.ofNat_inj.mp h₁)) (Fin.ext (Int.ofNat_inj.mp h₂))
  have hf (p : Fin n × Fin n) : F (u p) = F 0 := by
    unfold u
    rw [hb.nsmul p.2.val]
    simpa only [zero_add] using ha.nsmul p.1.val 0
  have hmem : Finset.univ.image u ⊆ box ((R + R) * n) := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    rw [box_mem_iff]
    intro j
    have hmul (i : Fin n) (c : Site) (hc : c ∈ box R) :
        |(i.val • c) j| ≤ (R : ℤ) * n := by
      rw [Pi.smul_apply, nsmul_eq_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _), mul_comm]
      exact mul_le_mul (abs_le.mpr ((box_mem_iff c R).mp hc j))
        (Int.ofNat_le.mpr i.isLt.le) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    apply abs_le.mp
    unfold u
    rw [Pi.add_apply, Nat.cast_mul, Nat.cast_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hmul p.1 a haR) (hmul p.2 b hbR))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hmem (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_image hu.injOn]
  simp [hf, Fintype.card_prod, sq]

/-- For linearly independent periods, use `LinearIndependent.pair_iff.mp` for the
first hypothesis. If both periods lie in `box R`, the `n²` translates indexed by
`Fin n × Fin n` lie in the box of radius `2Rn`. -/
theorem zero_of_sparse_orbit
    (h : ∀ p q : ℤ, p • a + q • b = (0 : Site) → p = 0 ∧ q = 0)
    {F : Site → ℝ}
    (ha : ∀ x, F (a + x) = F x) (hb : ∀ x, F (b + x) = F x)
    (hs : Tendsto (fun L : ℕ => (∑ x ∈ box L, F x ^ 2) / (L : ℝ)^2) atTop (𝓝 0)) :
    F 0 = 0 := by
  obtain ⟨R, hR, hr⟩ :=
    ((eventually_subset_box {a, b}).and (eventually_gt_atTop 0)).exists
  have hp : Function.Periodic F a := fun x => by rw [add_comm, ha]
  have hq : Function.Periodic F b := fun x => by rw [add_comm, hb]
  have hbound := orbit_bound (LinearIndependent.pair_iff.mpr h) hp hq
    (hR (by simp)) (hR (by simp))
  have hlarge : Tendsto (fun n : ℕ => (R + R) * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by omega)) tendsto_id
  have ht := (hs.comp hlarge).const_mul (((R + R : ℕ) : ℝ)^2)
  rw [mul_zero] at ht
  refine sq_eq_zero_iff.mp (le_antisymm (ge_of_tendsto ht ?_) (sq_nonneg _))
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, Nat.cast_mul, mul_pow]
  rw [← mul_div_assoc, mul_div_mul_left _ _ (by positivity), le_div_iff₀ (by positivity),
    mul_comm]
  exact hbound n

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
