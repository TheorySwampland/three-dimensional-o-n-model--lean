module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Model
public import ONModel3D.StatisticalMechanics.LeeYang.Comparison

/-! Linear fields and diagonal penalties away from the comparison axis,
continuity/cone-source.md, lines 7–21, 69–83 and 102–113, and
continuity/last-axis.md, lines 22–34. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open LeeYang

variable {I E : Type*} [Fintype I] {N : ℕ+} {a j : Fin N} {U : (I → Spin N) → ℝ}

def Allowed (a : Fin N) (U : (I → Spin N) → ℝ) : Prop :=
  ∃ (h A : I → Fin N → ℝ) (z : ℝ), (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i a = 0) ∧
    ∀ σ, U σ = linearField a h σ - (∑ i, ∑ j, A i j * (bias i j σ)^2) + z

theorem Allowed.projection (h : Allowed a U) (haj : a ≠ j) (f : I → ℝ) (t : ℝ) :
    Allowed a (fun σ => U σ + t * LeeYang.projection f j σ) := by
  obtain ⟨u, A, z, hA, ha, hu⟩ := h
  let w (i : I) (r : Fin N) := u i r + if r = j then t * f i else 0
  refine ⟨w, A, z, hA, ha, fun σ => ?_⟩
  have hlin : linearField a w σ = linearField a u σ + t * LeeYang.projection f j σ := by
    have hj : j ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨haj.symm, Finset.mem_univ _⟩
    simp only [linearField, w, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq_of_mem' _ _ _ hj, LeeYang.projection, Finset.mul_sum, mul_assoc]
  dsimp only
  rw [hlin, hu, add_right_comm _ z, sub_add_eq_add_sub]

theorem Allowed.admits (h : Allowed a U) : Admits a U := by
  obtain ⟨u, A, z, hA, ha, hu⟩ := h
  rw [funext hu]
  exact ((admits_field a u).pins hA ha).shift z

theorem admit_field [Fintype E] (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (haj : a ≠ j) (f g : I → ℝ) (t s : ℝ) (h : Allowed a U) :
    Admits a (field u v J j f g t s U) := by
  have h' := ((h.projection haj f t).projection haj g s).admits
  convert h'.edges Finset.univ u v (fun e _ => hJ e) using 1
  funext σ
  unfold field exchange
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
