module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Motion
import Mathlib.Tactic.FinCases

/-! Identify the unscaled reversed pattern in terms of the complex
window word. The two positive labels are positions zero and three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open FirstZero.Ball (RealWord word_limit)
open Collision.Split (bump bump_at)
open scoped Topology

variable {σ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2}

private theorem coefficient (i : Fin 4) (j : Fin 2) :
    Collision.Word.coefficient 2 2 i j =
      if j = 0 then (1:ℂ) else (pairedCharge i : ℂ) * Complex.I := by
  fin_cases i <;> fin_cases j <;> norm_num [Collision.Word.coefficient, pairedCharge, Fin.append] <;> rfl

private theorem expansion (hm : RepresentsMoments σ M) (f g : Fin 2 → RealTest) :
    (Collision.moment σ (List.ofFn f) (List.ofFn g)).re / 4 =
      ∑ l : Fin 4 → Fin 2, polarization pairedCharge l * RealWord σ l (Fin.append f g) := by
  rw [Collision.Word.expansion (products hm), Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [coefficient, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, polarization, RealWord]
  ring

private def order : Equiv.Perm (Fin 4) := Equiv.swap 1 3

def raw (P : Stress.Four) (q : Config 2 4) := ∑ l, polarization reversed l * P l q

def sample (σ : FieldLaw 2) (q : Config 2 4) (k : ℕ) : ℝ :=
  (Collision.moment σ (List.ofFn ![bump (q 0) k,bump (q 3) k])
    (List.ofFn ![bump (q 2) k,bump (q 1) k])).re / 4

theorem fixed (hm : RepresentsMoments σ M) (hk : RepresentsSeparated M K)
    {q : Config 2 4} (hq : Function.Injective q) :
    Tendsto (sample σ q) atTop (𝓝 (raw (K 4) q)) := by
  have he : raw (K 4) q = ∑ l, polarization pairedCharge l * K 4 l (q ∘ order) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr order.symm (Equiv.refl (Fin 2))) _ _ fun l => ?_
    change _ = polarization pairedCharge (l ∘ order) * K 4 (l ∘ order) (q ∘ order)
    rw [show pairedCharge = reversed ∘ order by funext i; fin_cases i <;> rfl,
      polarization_permute, permute_four hm hk order l q hq]
  rw [he]
  have ht := tendsto_finsetSum Finset.univ fun l _ =>
    (word_limit hm hk l (hq.comp order.injective)
      (F := fun k i => bump (q (order i)) k) Rotation.radius_tendsto
      (fun k i => bump_at (q (order i)) k)).const_mul (polarization pairedCharge l)
  refine ht.congr fun k => ?_
  have hf : Fin.append ![bump (q 0) k,bump (q 3) k] ![bump (q 2) k,bump (q 1) k] =
      (fun i => bump (q (order i)) k) := by
    funext i
    fin_cases i <;> rfl
  rw [sample, expansion hm, hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom
