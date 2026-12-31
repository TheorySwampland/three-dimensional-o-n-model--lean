module

public import ONModel3D.StatisticalMechanics.Cylinder.Cone.Linear
public import ONModel3D.StatisticalMechanics.LeeYang.Zero
public import ONModel3D.StatisticalMechanics.LeeYang.Interaction
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Action
import Mathlib.Tactic

/-! The light-cone test in Cartesian coordinates. It applies to the
actual quotient graph including coincident endpoints and multiple edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone

open MeasureTheory LeeYang PhaseDiagram
open FixedCenter.Large.Response (tilt)
open QuantumFieldTheory.SpinField.Critical.Activation (total)
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} {h A β : ℝ}

def source (g : Fin N → T → ℂ) : Axis T N → ℝ
  | none => 0
  | some (x, i) => if i = 0 then -(g i x).im else (g i x).re

def beam (h : ℝ) (g : Fin N → T → ℂ) : Axis T N → ℝ
  | none => 0
  | some (x, i) => if i = 0 then h + (g i x).re else (g i x).im

theorem beam_mem {g : Fin N → T → ℂ} (hA : 0 ≤ A)
    (hg : ∀ i x, ‖g i x‖ ≤ A) (ha : N.val * A < h/2) :
    beam h g ∈ future T 0 := by
  have hn : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
  have hw := le_mul_of_one_le_left hA hn
  refine ⟨rfl, fun x => ?_⟩
  have hp : N.val * A < beam h g (some (x, 0)) := by
    simp only [beam, ite_true]
    have := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hg 0 x))).1
    linarith only [ha, hw, this]
  refine ⟨(hA.trans hw).trans_lt hp, ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.univ.erase (0 : Fin N), A^2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [beam, ite_eq_right (Finset.mem_erase.mp hi).1, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans (hg i x)) 2
    _ ≤ ∑ _ : Fin N, A^2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ ((N.val:ℝ)*A)^2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hn (by decide)) (sq_nonneg _)
    _ < _ := pow_lt_pow_left₀ hp (hA.trans hw) (by decide)

variable [Fintype T]

def insert (g : Fin N → T → ℂ) (σ : T → Spin N) :=
  ∑ i, ∑ x, g i x * ((σ x).val i : ℂ)

theorem signal_eq (h : ℝ) (g : Fin N → T → ℂ) (σ : T → Spin N) :
    signal 0 (source g) σ + Complex.I * signal 0 (beam h g) σ =
      insert g σ + ((h * total 0 σ : ℝ) : ℂ) := by
  have he (x : T) (i : Fin N) :
      ((source g (some (x,i)) : ℂ) * spinChar 0 (x,i) σ +
        Complex.I * ((beam h g (some (x,i)) : ℂ) * spinChar 0 (x,i) σ)) =
      g i x * ((σ x).val i : ℂ) + if i = 0 then (h:ℂ) * (σ x).val 0 else 0 := by
    by_cases hi : i = 0
    · subst i
      apply Complex.ext <;> simp [source, beam, spinChar, phase]
      ring
    · apply Complex.ext <;> simp [source, beam, spinChar, phase, hi]
  simp only [signal_eq_sum, Fintype.sum_prod_type, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, insert, total, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

variable [AddCommGroup T]

theorem admits (p : Site →+ T) (N : ℕ+) (hβ : 0 ≤ β) :
    Admits (0 : Fin N) (fun σ : T → Spin N => β * torusEnergy p σ) := by
  have hc := (admits_field (0 : Fin N) (fun (_ : T) _ => 0)).edges
    (Finset.univ : Finset (T × Fin 3)) Prod.fst
    (fun e => e.1 + p (Pi.single e.2 1)) (J := fun _ => β) (fun _ _ => hβ)
  simpa only [linearField, zero_mul, Finset.sum_const_zero, zero_add, Fintype.sum_prod_type,
    torusEnergy, Finset.mul_sum] using hc

theorem nonzero (p : Site →+ T) (hβ : 0 ≤ β) {g : Fin N → T → ℂ}
    (hA : 0 ≤ A) (hg : ∀ i x, ‖g i x‖ ≤ A) (ha : N.val * A < h/2) :
    (∫ σ, Complex.exp (insert g σ + (tilt β p 0 h σ : ℂ)) ∂prior T N) ≠ 0 := by
  have he := (admits p N hβ).ne_zero (beam_mem hA hg ha)
    (show source g none = 0 from rfl)
  refine ne_of_eq_of_ne (integral_congr_ae (ae_of_all _ fun σ => ?_)) he
  simp only [signal_eq, FixedCenter.Large.Response.tilt, Complex.ofReal_add,
    FixedCenter.Large.action]
  exact congrArg Complex.exp (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone
end
