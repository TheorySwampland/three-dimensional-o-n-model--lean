module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Identity

/-! A centered singleton contributes only on supports containing it.
The full first variation therefore uses each sweep exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset Reference
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (Active Mode Fourier site site_mem)
open UniqueCFT.Report (Law)
open Precision.Activity (residue)
open Meet.Terminal (rule)
open scoped Classical

variable {A E Θ : Type} [Fintype A] [Fintype Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} {t Δ C : ℝ} {K : Channel (width m) A}
    {P : Fourier m A Θ Δ C} {mark : Fin 2 → A → ℝ}

private def exchange (i : Grid m) : Equiv.Perm (Word A m × A) :=
  let f : Word A m × A → Word A m × A := fun z => (Function.update z.1 i z.2,z.1 i)
  have h : Function.Involutive f := by
    rintro ⟨w,a⟩
    simp [f]
  ⟨f,f,h,h⟩

theorem inactive [Nonempty A] (i : Grid m) (V : Word A m → ℝ)
    (h : ∀ w, ∑ a, V (Function.update w i a) = 0)
    (s : Finset (Grid m)) (j : Fin s.card → Mode A) (hi : i ∉ s) :
    ∑ w, V w * symbol mark s j w = 0 := by
  let f : Word A m × A → ℝ := fun z => V z.1 * symbol mark s j z.1
  have hs : ∑ z, f z = ∑ z, f (exchange i z) := (Equiv.sum_comp (exchange i) f).symm
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hs
  have hz (w : Word A m) : ∑ a, f (exchange i (w,a)) = 0 := by
    rw [← zero_mul (symbol mark s j w),← h w,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    change V (Function.update w i a) * symbol mark s j (Function.update w i a) = _
    refine congrArg (_ * ·) (prod_congr rfl fun k _ => ?_)
    have he : site s k ≠ i := fun e => hi (e ▸ site_mem s k)
    rw [Function.update_of_ne he]
  simp only [hz,sum_const_zero] at hs
  simp only [f,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hs
  exact (mul_eq_zero.mp hs).resolve_left (by positivity)

namespace Bundle

variable (b : Bundle A E m r t)

theorem represents [Nonempty A] (i : Grid m) (x : A → E)
    (U V : Word A m → ℝ) (L : E →L[ℝ] ℝ)
    (h : ∀ w, ∑ a, V (Function.update w i a) = 0)
    (ha : ∀ (s : Active m t) j, i ∈ s.val →
      let y := b.sweep s j i
      ∃ O : ℕ → E →L[ℝ] ℝ, O 0 (y.start x) = ∑ w, V w * symbol mark s.val j w ∧
        O y.length = L ∧ ∀ k < y.length, (y.pass k).Exact U (O k) (O (k+1))) :
    b.Represents mark i x U V L := by
  intro s j
  by_cases hi : i ∈ s.val
  · obtain ⟨O,ho,hl,he⟩ := ha s j hi
    rw [← ho,← hl]
    exact (b.sweep s j i).identity U O he x
  rw [inactive i V h _ _ hi,b.silent_output s j hi,_root_.zero_apply,map_zero]
  simp only [b.silent_edit s j hi,_root_.zero_apply,mul_zero,sum_const_zero,zero_add]

theorem external (hc : Meet.Mixing.Interior K) (hp : P.Realizes K mark t)
    (p : Law A) (d : Children A E m) (U : Word A m → ℝ)
    (V : Grid m → Word A m → ℝ) (L : E →L[ℝ] ℝ)
    (h : ∀ i, b.Represents mark i (residue p (d i)) U (V i) L) (a : A) :
    (∑ i, ∑ w, V i w * (rule hc 0 w).mass a) +
      ∑ w, U w * (b.adjustment P).change p d w a =
        L (b.output P (fun i => residue p (d i)) a) := by
  simp only [Adjustment.change,adjustment,mul_sum,output,map_sum]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => b.transfer hc hp i _ U (V i) L (h i) a

end Bundle
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
