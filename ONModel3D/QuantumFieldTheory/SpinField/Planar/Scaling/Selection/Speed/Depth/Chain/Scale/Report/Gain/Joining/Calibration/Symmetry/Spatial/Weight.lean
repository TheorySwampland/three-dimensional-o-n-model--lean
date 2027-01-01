module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Depth

/-! The total coefficient is unchanged at each transported term
before any product is evaluated or summed over its inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Space Group3 digit)
open Letter.Period.Magnetic.Report (Mode Fourier Active site)
open scoped Classical

variable {A Θ : Type} [Fintype A] [Fintype Θ] {m : ℕ} {r Δ C : ℝ}
    {β : Group3 →* Equiv.Perm A} {P : Fourier m A Θ Δ C}

theorem Rotates.weight (hp : Rotates β P) (g : Space) (a : A)
    (s : Active m r) (j : Fin s.val.card → Mode A) :
    (∑ θ, P.coefficient (β (motion g) a) θ (move g s).val (modes g s β j)) =
      ∑ θ, P.coefficient a θ s.val j := by
  simp only [Fourier.coefficient,← Complex.re_sum]
  refine congrArg Complex.re (Eq.trans ?_ (hp g a _ (site s.val) j))
  refine sum_congr rfl fun θ _ => congrArg (_ * ·) ?_
  symm
  exact Fintype.prod_equiv (index g s) _ _ (fun i => by rw [placed,modes_apply])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial
end
