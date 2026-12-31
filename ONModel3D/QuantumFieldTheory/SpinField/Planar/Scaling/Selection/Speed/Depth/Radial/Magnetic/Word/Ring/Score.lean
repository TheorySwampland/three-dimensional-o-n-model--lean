module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Output

/-! Recover the hidden reports by their actual private draws.
The right score does not change when one resamples the inner
reports, and an arbitrary common-record score simply averages
over the inserted noise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open Recovery.Layer.Band.Tree (combine extract extra glue extract_glue extra_glue glue_extract
  outer group)
open Recovery.Letter (Word)
open Meet.Separation (Outside transition)
open UniqueCFT.Report (Law)
open Critical Finset
open scoped Classical

variable {A H : Type} [Fintype A] {p n N : ℕ}

open Recovery.Layer.Band.Tree (root)
variable {r : ℕ} (K : Site → Word H r → Law A) (b : Law A)

def inside (p : ℕ) (F : Word A n → ℝ) (y : Word A n) (x : Word H (combine p r)) :=
  (transition K (group H p r x)).mean fun u => F (glue p n u (extra p y))

def beyond (G : Outside A p N → ℝ) (y : Word A n) (z : Outside (Word H r) n N) :=
  (outside K z).mean fun u => G (extra p (glue n N y u))

def smear (p : ℕ) (g : Word A n → ℝ) (z : Outside A p n) :=
  (Law.array fun _ : ↥(box p) => b).mean fun u => g (glue p n u z)

theorem inside_bound {F : Word A n → ℝ} {B : ℝ} (h : ∀ y, |F y| ≤ B) (p : ℕ)
    (y : Word A n) (x : Word H (combine p r)) : |inside K p F y x| ≤ B :=
  Law.abs_mean_bound _ (fun _ => h _)

theorem beyond_bound {G : Outside A p N → ℝ} (h : ∀ y, |G y| ≤ 1)
    (y : Word A n) (z : Outside (Word H r) n N) : |beyond K G y z| ≤ 1 :=
  Law.abs_mean_bound _ (fun _ => h _)

theorem beyond_eq (G : Outside A p N → ℝ) (y : Word A n) (z : Outside (Word H r) n N)
    (u : Word A p) : beyond K G (glue p n u (extra p y)) z = beyond K G y z := by
  unfold beyond
  apply congrArg (outside K z).mean
  funext a
  apply congrArg G
  funext i
  simp only [extra,glue]
  split
  · rw [dite_eq_right (mem_sdiff.mp i.property).2]
  rfl

theorem score_sum (hp : p ≤ n) (w : Word (Word H r) n) (F : Word A n → ℝ)
    (g : Word A n → ℝ) :
    ∑ y, (transition (hide b p K) w).mass y *
      (inside K p F y ((group H p r).symm (extract hp w)) * g y) =
      ∑ y, (transition K w).mass y * (F y * smear b p g (extra p y)) := by
  let B := Law.array fun _ : ↥(box p) => b
  have h₁ : transition (hide b p K) (extract hp w) = B := by
    unfold transition B
    apply congrArg Law.array
    funext i
    simp [hide,i.property]
  have h₂ : outside (hide b p K) (extra p w) = outside K (extra p w) := by
    unfold outside
    apply congrArg Law.array
    funext i
    simp [hide,(mem_sdiff.mp i.property).2]
  rw [split_transition K hp,split_transition (hide b p K) hp,h₁,h₂]
  simp only [inside,Equiv.apply_symm_apply,extra_glue,smear,Law.mean,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold B; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
