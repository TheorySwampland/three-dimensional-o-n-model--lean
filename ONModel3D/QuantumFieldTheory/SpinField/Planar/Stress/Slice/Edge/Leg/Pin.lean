module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Lipschitz

/-!
# Evaluation of a single magnetic test at the stress center

The auxiliary configuration only enters the tests. The kernel still
sees the unmodified spectator configuration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

namespace Slice.Leg

def pin (k : Fin n) (Y : Config 2 (n+1)) : Config 2 (n+1) :=
  Function.update Y k.succ (Y 0)

theorem pin_zero (k : Fin n) (Y : Config 2 (n+1)) : pin k Y 0 = Y 0 :=
  Function.update_of_ne (Fin.succ_ne_zero k).symm _ _

theorem pin_self (k : Fin n) (Y : Config 2 (n+1)) : pin k Y k.succ = Y 0 :=
  Function.update_self _ _ _

theorem pin_other {i k : Fin n} (hi : i ≠ k) (Y : Config 2 (n+1)) :
    pin k Y i.succ = Y i.succ :=
  Function.update_of_ne (fun h => hi (Fin.succ_injective _ h)) _ _

theorem pin_continuous (k : Fin n) : Continuous (pin k) :=
  (continuous_update k.succ).comp (continuous_id.prodMk (continuous_apply 0))

theorem pin_dist (k : Fin n) (Y : Config 2 (n+1)) :
    ‖pin k Y - Y‖ ≤ ‖Y k.succ - Y 0‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Pi.sub_apply]
  by_cases hi : i = k.succ
  · subst i
    rw [pin_self, norm_sub_rev]
  · rw [pin, Function.update_of_ne hi, sub_self, norm_zero]
    exact norm_nonneg _

def difference (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) (k : Fin n) : Coeff n :=
  testWeight f A (fun _ => 1) - fun l b => testWeight f A (fun _ => 1) l b ∘ pin k

theorem difference_eq (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) (k : Fin n)
    (l : Fin n → Fin 2) (b : Fin 3 × Fin 3) (Y : Config 2 (n+1)) :
    difference f A k l b Y = A (Y 0) b.1 b.2 / 2 *
      ((f k (Y k.succ) (l k) - f k (Y 0) (l k)) *
        ∏ i ∈ Finset.univ.erase k, f i (Y i.succ) (l i)) := by
  have he : (∏ i ∈ Finset.univ.erase k, f i (pin k Y i.succ) (l i)) =
      ∏ i ∈ Finset.univ.erase k, f i (Y i.succ) (l i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [pin_other (Finset.mem_erase.mp hi).1]
  simp only [difference, Pi.sub_apply, Function.comp_apply, testWeight, one_mul, pin_zero]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ (fun i => f i (pin k Y i.succ) (l i)) (Finset.mem_univ k),
    he, pin_self, sub_mul, mul_sub]

theorem difference_lipschitz (f : Fin n → SpinTest 2) (hA : IsWindow A) :
    ∃ M : ℝ, 0 < M ∧ ∀ k l b (Y : Config 2 (n+1)),
      |difference f A k l b Y| ≤ M * ‖Y k.succ - Y 0‖ := by
  obtain ⟨C,hC,hf,hg⟩ := test_lipschitz f
  have ha (b : Fin 3 × Fin 3) : ∃ D : ℝ, ∀ x, |A x b.1 b.2 / 2| ≤ D := by
    have hc : HasCompactSupport (fun x => A x b.1 b.2 / 2) :=
      hA.1.comp_left (g := fun T : Tensor => T b.1 b.2 / 2) (by simp)
    obtain ⟨D,hD⟩ := hc.exists_bound_of_continuous
      ((hA.continuous_entry b.1 b.2).div_const 2)
    exact ⟨D, fun x => by simpa only [Real.norm_eq_abs] using hD x⟩
  choose D hD using ha
  obtain ⟨E,hE⟩ := Finite.exists_le D
  refine ⟨(|E|+1) * (C * C^(n-1)), by positivity, ?_⟩
  intro k l b Y
  have hh : |∏ i ∈ Finset.univ.erase k, f i (Y i.succ) (l i)| ≤ C^(n-1) := by
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i _ => hf i (Y i.succ) (l i))).trans_eq ?_
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  rw [difference_eq, abs_mul, abs_mul _ (∏ i ∈ Finset.univ.erase k, _)]
  refine (mul_le_mul ((hD b (Y 0)).trans ((hE b).trans
    ((le_abs_self E).trans (le_add_of_nonneg_right zero_le_one))))
      (mul_le_mul (hg k (Y k.succ) (Y 0) (l k)) hh (abs_nonneg _) (by positivity))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)).trans_eq ?_
  ring

end Slice.Leg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
