module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Realize

/-! The unique constant mode stays at a single index. Its
coefficient is the sum of the displaced constant coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Space Group3 digit)
open Letter.Period.Magnetic.Report (Mode Fourier)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical

variable {A Θ : Type} [Fintype A] [Fintype Θ] {m : ℕ} {Δ C : ℝ}
    (β : Group3 →* Equiv.Perm A) (P : Fourier m A Θ Δ C)

def Rotates : Prop :=
  ∀ g : Space, ∀ a n (s : Fin n → Grid m) (j : Fin n → Mode A),
    (∑ θ, P.amp (β (motion g) a) θ *
      ∏ i, P.z θ (digit g m (s i)) (mode β g (j i))) =
    ∑ θ, P.amp a θ * ∏ i, P.z θ (s i) (j i)

theorem motion_mul (g h : Space) : motion (g*h) = motion g * motion h := by
  simp [motion]

omit [Fintype A] in
theorem mode_mul (g h : Space) (j : Mode A) :
    mode β g (mode β h j) = mode β (g*h) j := by
  rw [mode,mode,mode,motion_mul,map_mul]
  cases j <;> rfl

theorem rotates : Rotates β (average β P) := by
  intro g a n s j
  rw [expand β P _ (fun v => ∏ i, v (digit g m (s i)) (mode β g (j i))),
    expand β P _ (fun v => ∏ i, v (s i) (j i))]
  refine congrArg (_ * ·) (Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_)
  change _ = ∑ θ, P.amp (β (motion (h*g)) a) θ * ∏ i, z β P (h*g,θ) (s i) (j i)
  rw [motion_mul,map_mul]
  refine sum_congr rfl fun θ _ => congrArg (P.amp (β (motion h) (β (motion g) a)) θ * ·) ?_
  refine prod_congr rfl fun i _ => ?_
  simp only [z,mode_mul]
  rw [← show digit (h*g) m (s i) = digit h m (digit g m (s i)) from
    digit_mul (motion h) (motion g) (s i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial
end
