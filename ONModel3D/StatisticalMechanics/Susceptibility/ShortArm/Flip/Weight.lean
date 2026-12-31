module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flip.Action
import Mathlib.Tactic

/-! The weight of a closed bond cancels its signed interaction exactly.
For an open bond the two sites are flipped together. No division by the
probability of a prescribed set of flags is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flip

open FixedCenter.Large
open ExternalField (Profile action source)
open ExternalField.Decay (target)
open ShortArm.Flag (Bond axis bonds conn weight prob axis_of_mem)
open Cut (outer)
open scoped InnerProductSpace

variable {N : ℕ+} {Λ U : Finset Site} {D : Finset Bond} {s : ↥Λ → ℤˣ}
    {w : Profile N}

theorem closed (β : ℝ) (t : Site → ℝ) (e : Bond) :
    (1 - prob β t e) * Real.exp (β * (t e.1 * t (target e))) =
      Real.exp (-β * |t e.1 * t (target e)|) := by
  rw [prob,sub_sub_cancel,← Real.exp_add]
  congr 1
  rcases le_total 0 (t e.1 * t (target e)) with h | h
  · rw [max_eq_left h,abs_of_nonneg h]
    ring
  rw [max_eq_right h,abs_of_nonpos h]
  ring

theorem abs_axis (a : Fin N) (s : ↥Λ → ℤˣ) (σ : Pattern N Λ) (x : Site) :
    |axis a (Sign.flip a s σ) x| = |axis a σ x| := by
  by_cases hx : x ∈ Λ
  · rw [axis_of_mem _ _ hx,axis_of_mem _ _ hx,Sign.flip_hidden,abs_mul,Sign.abs_unit,one_mul]
  simp only [Flag.axis_of_notMem _ _ hx]

private theorem open_product (a : Fin N)
    (hd : ∀ x y : ↥Λ, x.val ∉ U → y.val ∉ U → conn D x.val y.val → s x = s y)
    (σ : Pattern N Λ) {e : Bond} (he : e ∈ outer Λ U) (ho : e ∈ D) :
    axis a (Sign.flip a s σ) e.1 * axis a (Sign.flip a s σ) (target e) =
      axis a σ e.1 * axis a σ (target e) := by
  obtain ⟨hx,hy⟩ := Flag.mem_bonds.mp he
  obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_sdiff.mp hy
  have hs := hd ⟨e.1,hx⟩ ⟨target e,hy⟩ hx' hy' (Flag.conn_edge ho)
  simp only [axis_of_mem _ _ hx, axis_of_mem _ _ hy, Sign.flip_hidden, hs]
  rw [mul_mul_mul_comm,← sq,Sign.unit_sq,one_mul]

theorem weight_energy (β : ℝ) (a : Fin N)
    (hd : ∀ x y : ↥Λ, x.val ∉ U → y.val ∉ U → conn D x.val y.val → s x = s y)
    (σ : Pattern N Λ) :
    Flag.weight β (outer Λ U) (axis a (Sign.flip a s σ)) D *
      Real.exp (energy β (Λ \ U) (axis a (Sign.flip a s σ))) =
    Flag.weight β (outer Λ U) (axis a σ) D * Real.exp (energy β (Λ \ U) (axis a σ)) := by
  simp only [Flag.weight,outer,energy,Finset.mul_sum,Real.exp_sum,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e he => ?_
  by_cases ho : e ∈ D
  · simp only [ite_eq_left ho,prob,open_product a hd σ he ho]
  rw [ite_eq_right ho,ite_eq_right ho,closed,closed,abs_mul,abs_mul,abs_axis,abs_axis]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flip
end
