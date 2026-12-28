module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Localization
import Mathlib.Tactic.Positivity

/-! To bound spatial increments it suffices to estimate the
residual of each positive iterate on ordinary boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal

open Reference Reading Reading.Orbit
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

theorem of_residual {H : ℕ} {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (ht : ∀ n j, cutoff H n < j → n+3 ≤ j)
    (h : ∀ (t n : ℕ) (d : (↥(box n) → A) → ℝ) (j : ℕ),
      cutoff H n < j+2 → n+1 ≤ j →
        let f := (Hilbert.tests q).expand (box n) d
        let g := (step hk ^ (t+1)) f
        ‖g - (source hk).localize (box j) g‖ ≤ C * ((((j+2:ℕ):ℝ)+1) * s^(j+2)) * ‖f‖) :
    Localization hk H s C := by
  intro t n a j hj
  have hb := ht n j hj
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
  rw [add_comm 2] at hj hb ⊢
  have hn : cubes.box n ⊆ box n := cubes.increase (Nat.le_succ n)
  dsimp only
  rw [(Hilbert.tests q).expand_refine hn]
  let d := a ∘ Reading.project hn
  let f := (Hilbert.tests q).expand (box n) d
  refine (slice_bound hk (j+1) ((step hk ^ t) f)).trans ?_
  change ‖(step hk ^ t) f - (source hk).localize (box j) ((step hk ^ t) f)‖ ≤
    C * ((((j+2:ℕ):ℝ)+1) * s^(j+2)) * ‖f‖
  have hn' : n+1 ≤ j := by omega
  cases t with
  | zero =>
    have hs : box n ⊆ box j := cubes.increase
      (Nat.succ_le_succ ((Nat.le_succ n).trans hn'))
    have hz : (source hk).localize (box j) f = f := (source hk).localize_expand hs d
    rw [pow_zero,one_apply_eq_self,hz,sub_self,norm_zero]
    positivity
  | succ t => exact h t n d j hj hn'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal
