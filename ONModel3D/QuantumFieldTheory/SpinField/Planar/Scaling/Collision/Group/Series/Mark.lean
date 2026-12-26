module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Series.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Series.Mark.Left

/-!
# Extracting marked vertical arrows

Two marks of the same orientation see the remaining multiplicity
after the first removal. Opposite orientations have separate counts.
The identities include coincident vertices and zero rates.
-/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.SummableAt

variable {I : Type} [Fintype I] [DecidableEq I] {v : I → ℝ} {F : Payoff I}

theorem mark_right (hF : SummableAt v F) (i : I) :
    SummableAt v (fun a b => (b i : ℝ) * F a (b - Pi.single i 1)) :=
  (hF.swap.mark_left i).swap

theorem mix_mark_right (hF : SummableAt v F) (i : I) :
    mix v (fun a b => (b i : ℝ) * F a (b - Pi.single i 1)) = v i * mix v F := by
  have h := hF.swap.mix_mark_left i
  rw [mix_swap v F] at h
  rw [← mix_swap]
  exact h

theorem mark_ll (hF : SummableAt v F) (i j : I) :
    SummableAt v (fun a b => (a i : ℝ) * (a - Pi.single i 1 : I → ℕ) j *
      F (a - Pi.single i 1 - Pi.single j 1) b) := by
  simpa only [mul_assoc] using (hF.mark_left j).mark_left i

theorem mix_mark_ll (hF : SummableAt v F) (i j : I) :
    mix v (fun a b => (a i : ℝ) * (a - Pi.single i 1 : I → ℕ) j *
      F (a - Pi.single i 1 - Pi.single j 1) b) = v i * v j * mix v F := by
  have h := (hF.mark_left j).mix_mark_left i
  rw [hF.mix_mark_left j] at h
  simpa only [mul_assoc] using h

theorem mark_lr (hF : SummableAt v F) (i j : I) :
    SummableAt v (fun a b => (a i : ℝ) * b j * F (a - Pi.single i 1) (b - Pi.single j 1)) := by
  simpa only [mul_assoc] using (hF.mark_right j).mark_left i

theorem mix_mark_lr (hF : SummableAt v F) (i j : I) :
    mix v (fun a b => (a i : ℝ) * b j * F (a - Pi.single i 1) (b - Pi.single j 1)) =
      v i * v j * mix v F := by
  have h := (hF.mark_right j).mix_mark_left i
  rw [hF.mix_mark_right j] at h
  simpa only [mul_assoc] using h

theorem mark_rr (hF : SummableAt v F) (i j : I) :
    SummableAt v (fun a b => (b i : ℝ) * (b - Pi.single i 1 : I → ℕ) j *
      F a (b - Pi.single i 1 - Pi.single j 1)) := by
  exact (hF.swap.mark_ll i j).swap

theorem mix_mark_rr (hF : SummableAt v F) (i j : I) :
    mix v (fun a b => (b i : ℝ) * (b - Pi.single i 1 : I → ℕ) j *
      F a (b - Pi.single i 1 - Pi.single j 1)) = v i * v j * mix v F := by
  have h := hF.swap.mix_mark_ll i j
  rw [mix_swap v F] at h
  rw [← mix_swap]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.SummableAt
