module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Polar.Feature

/-! A spherical Laplacian in both variables removes one angular degree
without losing positivity. Finite iteration tests each Legendre coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Polar

open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry Stress.Insertion.Radial
open Matrix Polynomial Real
open scoped InnerProductSpace Topology ContDiff

variable {i j : Fin 3} {x y : Point 2}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F H : Point 2 → E} {s : Finset ℕ} {a c : ℕ → ℝ}

def shift (k : ℕ) (F : Point 2 → E) (x : Point 2) :=
  acceleration F x 0 1 + acceleration F x 0 2 + acceleration F x 1 2 + energy k • F x

theorem Expansion.step (h : Expansion F H s c) (ha : Expansion F F s a) (k : ℕ) :
    Expansion (shift k F) H s (fun l => (energy k - energy l) * c l) := by
  intro u v hu hv
  rw [shift,inner_add_left,inner_add_left,inner_add_left,real_inner_smul_left,
    h.arc ha hu hv (by decide : (0:Fin 3) ≠ 1),h.arc ha hu hv (by decide : (0:Fin 3) ≠ 2),
    h.arc ha hu hv (by decide : (1:Fin 3) ≠ 2),h u v hu hv,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_add,← mul_add,leg_sum l hu hv]
  ring

theorem Expansion.shifted (h : Expansion F F s c) (k : ℕ) :
    Expansion (shift k F) (shift k F) s (fun l => (energy k - energy l)^2 * c l) := by
  simpa only [sq,mul_assoc] using ((h.step h k).symm.step h k)

theorem Expansion.drop (h : Expansion F F s c) (k : ℕ) :
    Expansion (shift k F) (shift k F) (s.erase k) (fun l => (energy k - energy l)^2 * c l) := by
  intro u v hu hv
  rw [h.shifted k _ _ hu hv]
  symm
  refine Finset.sum_subset (Finset.erase_subset _ _) fun m hm he => ?_
  have hk : m = k := Classical.byContradiction fun hn => he (Finset.mem_erase.mpr ⟨hn,hm⟩)
  simp [hk]

/-- Coefficient positivity for an arbitrary real Hilbert realization
of a finite zonal polynomial in three dimensions. -/
theorem Expansion.nonneg (h : Expansion F F s c) {l : ℕ} (hl : l ∈ s) : 0 ≤ c l := by
  induction s using Finset.strongInductionOn generalizing F c with
  | _ s ih =>
    rcases (s.erase l).eq_empty_or_nonempty with he | hn
    · have he' := Finset.insert_erase hl
      rw [he,Finset.insert_empty] at he'
      have ha : radius (axis (0 : Fin 3)) = 1 := by
        norm_num [radius,axis,Pi.single_apply]
      have hd := h _ _ ha ha
      rw [← he',Finset.sum_singleton,← radius_sq,ha,one_pow,leg_one,mul_one,
        real_inner_self_eq_norm_sq] at hd
      exact hd ▸ sq_nonneg _
    obtain ⟨k,hk⟩ := hn
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hk
    have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr (energy_strict.injective.ne hne))
    exact nonneg_of_mul_nonneg_right
      (ih _ (Finset.erase_ssubset hm) (h.drop k) (Finset.mem_erase.mpr ⟨hne.symm,hl⟩)) hpos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Polar
end
