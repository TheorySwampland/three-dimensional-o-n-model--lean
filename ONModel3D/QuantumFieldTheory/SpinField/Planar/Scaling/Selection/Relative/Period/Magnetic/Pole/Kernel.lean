module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Feedback

/-! A critical coefficient is uniquely determined by the sampled recurrence and its initial detector reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


variable {H K W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K}
    {e : W →L[ℝ] H} {q : ℝ} {p : ℕ}

open Network.Flow.Channel (rest coefficient)

local notation "R" => rest t f g D
local notation "B" => t.comp (f.comp D)


open Network.Flow.Cut (Feedback past)

theorem lift_solution {y : ℕ → K} (h : Near (past (coefficient t f g D) y) y) :
    ∃ z : ℕ → H, Lifted t f g D y z := by
  let a : Feedback H K := ⟨R,B,g⟩
  refine ⟨a.state y,a.state_succ y,?_⟩
  have h₀ : (fun n => g (a.state y n)) = past (coefficient t f g D) y :=
    funext fun n => (a.kernel_past y n).symm
  rwa [h₀]

variable [CompleteSpace H]

theorem unique (hc : Channel t f g D e q)
    (hp : p ≠ 0) (ht : ∀ x, (t^p) x = x → t x = x)
    {P : K →L[ℝ] W} (hP : P.comp (g.comp e) = 1) {y : ℕ → K} {d : ℕ}
    (hy : (delta p)^[d] y = 0) (hz : P (y 0) = 0)
    (h : Near (past (coefficient t f g D) y) y) : y = 0 := by
  obtain ⟨z,hz'⟩ := lift_solution h
  exact hz'.normalized hc hp ht hy hP hz

def Simple (L : ℕ → K →L[ℝ] K) (P : K →L[ℝ] W) (p : ℕ) : Prop :=
  ∀ (y : ℕ → K) (d : ℕ), (delta p)^[d] y = 0 → P (y 0) = 0 → Near (past L y) y → y = 0

theorem simple (hc : Channel t f g D e q)
    (hp : p ≠ 0) (ht : ∀ x, (t^p) x = x → t x = x)
    {P : K →L[ℝ] W} (hP : P.comp (g.comp e) = 1) :
    Simple (coefficient t f g D) P p :=
  fun _ _ => unique hc hp ht hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
