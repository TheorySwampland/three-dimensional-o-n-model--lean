module

public import ONModel3D.Definition
import ONModel3D.StatisticalMechanics.Cylinder
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Finite sets of representatives in the area count of ising-ii/lateral.md,
lines 7–30, and os/vector/surface.md, lines 90–96. The same square of
periods fits around each representative once the box contains them all. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter PhaseDiagram.Pressure

variable {a b : Site} {F : Site → ℝ}

private theorem coset_count
    (hi : ∀ p q : ℤ, p • a + q • b = (0 : Site) → p = 0 ∧ q = 0)
    (ha : Function.Periodic F a) (hb : Function.Periodic F b)
    {R n : ℕ} (haR : a ∈ box R) (hbR : b ∈ box R)
    {J : Finset Site} (hn : J ⊆ box n)
    (hj : ∀ x ∈ J, ∀ y ∈ J, ∀ p q : ℤ, p • a + q • b + x = y → x = y) :
    (n : ℝ)^2 * (∑ x ∈ J, F x ^ 2) ≤ ∑ x ∈ box ((R + R + 1) * n), F x ^ 2 := by
  let u (p : Site × Fin n × Fin n) := p.2.1.val • a + p.2.2.val • b + p.1
  let D := J ×ˢ (Finset.univ : Finset (Fin n × Fin n))
  have hu : Set.InjOn u (D : Set (Site × Fin n × Fin n)) := by
    rintro ⟨x,p,q⟩ hx ⟨y,r,s⟩ hy h
    change p.val • a + q.val • b + x = r.val • a + s.val • b + y at h
    have he : ((p.val : ℤ) - r.val) • a + ((q.val : ℤ) - s.val) • b + x = y := by
      simp only [sub_smul, natCast_zsmul]
      apply add_left_cancel (a := r.val • a + s.val • b)
      rw [← h]
      abel
    have hxy := hj x (Finset.mem_product.mp hx).1 y (Finset.mem_product.mp hy).1 _ _ he
    obtain ⟨hp, hq⟩ := hi _ _ (add_right_cancel (he.trans (hxy.symm.trans (zero_add x).symm)))
    exact Prod.ext hxy (Prod.ext (Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp hp)))
      (Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp hq))))
  have hm : D.image u ⊆ box ((R + R + 1) * n) := by
    intro y hy
    obtain ⟨⟨x,p,q⟩, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [box_mem_iff]
    intro j
    have hmul (i : Fin n) (c : Site) (hc : c ∈ box R) :
        |(i.val • c) j| ≤ (R : ℤ) * n := by
      rw [Pi.smul_apply, nsmul_eq_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _), mul_comm]
      exact mul_le_mul (abs_le.mpr ((box_mem_iff c R).mp hc j))
        (Int.ofNat_le.mpr i.isLt.le) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hxj := abs_le.mpr ((box_mem_iff x n).mp (hn (Finset.mem_product.mp hx).1) j)
    apply abs_le.mp
    change |(p.val • a) j + (q.val • b) j + x j| ≤ _
    simp only [Nat.cast_mul, Nat.cast_add, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hmul p a haR) (hmul q b hbR))) hxj)
  have hf (x : Site) (p : Fin n × Fin n) : F (u (x,p)) = F x := by
    change F (p.1.val • a + p.2.val • b + x) = _
    rw [add_comm _ x, ← add_assoc, hb.nsmul p.2.val, ha.nsmul p.1.val]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_image hu, Finset.sum_product]
  simp [hf, Fintype.card_prod, sq, Finset.mul_sum]

theorem coset_bound (hi : ∀ p q : ℤ, p • a + q • b = (0 : Site) → p = 0 ∧ q = 0)
    (ha : ∀ x, F (a + x) = F x) (hb : ∀ x, F (b + x) = F x)
    {K : ℝ} (hs : ∀ᶠ L : ℕ in atTop, (∑ x ∈ box L, F x ^ 2) ≤ K * (L : ℝ)^2) :
    ∃ C : ℝ, ∀ J : Finset Site,
      (∀ x ∈ J, ∀ y ∈ J, ∀ p q : ℤ, p • a + q • b + x = y → x = y) →
        (∑ x ∈ J, F x ^ 2) ≤ C := by
  obtain ⟨R, hR⟩ := (eventually_subset_box {a, b}).exists
  refine ⟨K * ((R + R + 1 : ℕ) : ℝ)^2, fun J hj => ?_⟩
  have ht : Tendsto (fun n : ℕ => (R + R + 1) * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (Nat.succ_pos _)) tendsto_id
  obtain ⟨n, hn, hJ, hs'⟩ :=
    ((eventually_gt_atTop 0).and ((eventually_subset_box J).and (ht.eventually hs))).exists
  have hp : Function.Periodic F a := fun x => by rw [add_comm, ha]
  have hq : Function.Periodic F b := fun x => by rw [add_comm, hb]
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) 2)
  refine ((coset_count hi hp hq (hR (by simp)) (hR (by simp)) hJ hj).trans hs').trans_eq ?_
  rw [Nat.cast_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
