module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Difference
public import ONModel3D.StatisticalMechanics.LayerBridge.Face
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Stationary
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Copy the central face along an invariant axis, counting each internal
oriented bond once, os/vector/surface.md, line 120. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open LayerChain Prism PhaseDiagram XY.Current

theorem face_energy_le (k : Fin 3) (L : ℕ) (m : Site → ℝ)
    (hm : ∀ x, m (Pi.single k 1 + x) = m x) :
    (L : ℝ) * energy (face k L) m ≤ energy (box L) m := by
  let u (t : ℕ) : Site := Pi.single k (t : ℤ)
  have ht (t : ℕ) (x : Site) : m (u t + x) = m x := by
    induction t with
    | zero => simp [u]
    | succ t ih =>
      have hu : u (t+1) = Pi.single k 1 + u t := by
        simp only [u, Nat.cast_add, Nat.cast_one, add_comm (t : ℤ), Pi.single_add]
      rw [hu, add_assoc, hm, ih]
  have hb {t : ℕ} (h : t ∈ Finset.range L) {x : Site} (hx : x ∈ face k L) :
      u t + x ∈ box L := by
    have he := Finset.mem_range.mp h
    refine (Pressure.box_mem_iff _ _).mpr fun j => ?_
    by_cases hj : j = k
    · subst j
      simp only [Pi.add_apply, u, Pi.single_eq_same, face_flat k L _ hx]
      omega
    · simpa only [Pi.add_apply, u, Pi.single_eq_of_ne hj, zero_add] using
        (Pressure.box_mem_iff _ _).mp (Finset.mem_filter.mp hx).1 j
  let S := Finset.range L ×ˢ internalBonds (face k L)
  let p (a : ℕ × LatticeBond) := moveBond (u a.1) a.2
  have hp (t : ℕ) (e : LatticeBond) : target (p (t,e)) = u t + target e :=
    add_assoc _ _ _
  have hi : Set.InjOn p (S : Set (ℕ × LatticeBond)) := by
    have hh (a : ℕ × LatticeBond) (ha : a ∈ S) : (p a).1 k = (a.1 : ℤ) := by
      change (u a.1 + a.2.1) k = _
      simp only [Pi.add_apply, u, Pi.single_eq_same,
        face_flat k L _ (mem_internal.mp (Finset.mem_product.mp ha).2).1, add_zero]
    rintro ⟨t,e⟩ he ⟨s,f⟩ hf h
    have hts : t = s := Nat.cast_injective (R := ℤ)
      ((hh _ he).symm.trans ((congrArg (fun b : LatticeBond => b.1 k) h).trans (hh _ hf)))
    subst s
    exact Prod.ext rfl ((moveBond (u t)).injective h)
  have hs : S.image p ⊆ internalBonds (box L) := by
    intro e he
    obtain ⟨⟨t,f⟩, hf, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨ht', hf'⟩ := Finset.mem_product.mp hf
    obtain ⟨hx, hy⟩ := mem_internal.mp hf'
    exact mem_internal.mpr ⟨hb ht' hx, (hp t f).symm ▸ hb ht' hy⟩
  calc
    _ = ∑ e ∈ S.image p, (m e.1 - m (target e))^2 := by
      rw [Finset.sum_image hi]
      unfold S
      rw [Finset.sum_product]
      have he (t : ℕ) (e : LatticeBond) : (p (t,e)).1 = u t + e.1 := rfl
      simp only [hp, he, ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul, energy]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
end
