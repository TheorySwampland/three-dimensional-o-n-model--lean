module

public import ONModel3D.StatisticalMechanics.Susceptibility.Velocity.Definition

/-! Restrict the test field to a finite region of the torus. On both
sides the factor h² in the phase form cancels. Only the denominator
still depends explicitly on that factor. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity

open PhaseDiagram.Threshold (Side Cube project)
open QuantumFieldTheory.SpinField.NonGaussian (betaChi)
open QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos)

section Restrict

variable {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (h : ℝ)

theorem weak_sum (f : V → ℝ) :
    ∑ x, weak S h x * f x = h * ∑ x ∈ S, f x := by
  simp only [weak, ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.mul_sum]

variable [AddCommGroup V] (K : V → ℝ)

theorem weak_pair (q : V → V → ℝ) :
    ∑ x, ∑ y, weak S h x * weak S h y * K (y-x) * q x y = h^2 * pair S K q := by
  calc
    _ = ∑ x, weak S h x * ∑ y, weak S h y * (K (y-x) * q x y) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by
      simp_rw [weak_sum]
      rw [← Finset.mul_sum, ← mul_assoc, ← sq]
      rfl

theorem weak_total :
    Ray.total (fun x y => K (y-x)) (weak S h) =
      h^2 * pair S K (fun _ _ => 1) := by
  simpa only [Ray.total, mul_one] using weak_pair S h K (fun _ _ => 1)

theorem weak_form (f : V → ℝ) :
    Ray.form (fun x y => K (y-x)) (weak S h) f = h^2 * pair S K (gap f) :=
  weak_pair S h K (gap f)

theorem full_form (f : V → ℝ) :
    Ray.form (fun x y => K (y-x)) (fun _ => h) f = h^2 * pair Finset.univ K (gap f) := by
  have he : weak (Finset.univ : Finset V) h = fun _ => h := by funext x; simp [weak]
  rw [← he, weak_form]

end Restrict

theorem finite {C h : ℝ} (hr : Ray.Estimate C) (hh : 0 < h)
    {L : Side} (S : Finset (Cube L)) (f : Cube L → ℝ) :
    pair S (periodic 0 L) (gap f) ≤
      C * (1 + h^2 * pair S (periodic 0 L) (fun _ _ => 1)) *
        pair Finset.univ (periodic h L) (gap f) := by
  let u : Cube L × Fin 3 → Cube L := Prod.fst
  let v := FixedCenter.Large.target (project L)
  let J : Cube L × Fin 3 → ℝ := fun _ => betaChi
  have ht (t : ℝ) : Ray.T u v J (fun _ => t) = fun x y => periodic t L (y-x) :=
    funext fun x => funext fun y => Stiffness.Slab.kernel_shift (project L) x y
  have ht₀ : Ray.T u v J 0 = fun x y => periodic 0 L (y-x) := ht 0
  have h₁ := hr u v (J := J) (A := J) (w := weak S h) (fun _ => betaChi_pos.le)
    (fun _ => le_rfl) (fun _ => ite_nonneg hh.le le_rfl)
    (fun _ => by unfold weak; split; exact le_rfl; exact hh.le) hh f
  rw [ht₀, ht h, weak_total, weak_form, full_form, mul_left_comm _ (h^2)] at h₁
  exact le_of_mul_le_mul_left h₁ (sq_pos_of_pos hh)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity
