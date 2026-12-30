module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.State

/-! The coefficients produced by one template depend only on the hidden
functions. In particular, the private changes need not be known to read
the kernel of the recursion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Reference Critical Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)

local notation "Ω" => SpinConfiguration 2

variable {E : Type*} (m : ℕ) (r : ℕ → ℕ)
    (low : ℕ → E → Ω → ℝ) (coef : ℕ → (Ω → ℝ) → E)

/-- Hidden state starting from a function of the wall at level a. -/
def hiddenAt (a : ℕ) (X : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => X
  | l+1 =>
    let F := hiddenAt a X l
    descend m (r (a+l)) (r (a+l+1)) (low (a+l)) (coef (a+l) F) F

theorem evolve_first {A : Type} [Fintype A] (K : Channel (width m) A) (c : Law A)
    (ℓ : ℕ → ℕ) (U : ℕ → Sensor Ω A) (a : ℕ) (X : Ω → ℝ) (V : Ω → A → ℝ) (l : ℕ) :
    (evolve K c ℓ (fun j => r (a+j)) (fun j => r (a+j)) U
      (fun j => low (a+j)) (fun j => coef (a+j)) X V l).1 = hiddenAt m r low coef a X l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [evolve,hiddenAt]
    dsimp only
    rw [ih]
    rfl

/-- Shift a removed function to the next wall and measure the subsequent
sequence of removed coefficients. -/
def kernelAt (a : ℕ) (x : E) (l : ℕ) : E :=
  coef (a+1+l) (hiddenAt m r low coef (a+1)
    (fromWall (r (a+1)) (gather (r a) m (low a x))) l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
