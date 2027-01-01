module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Observation
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Read one coordinate of a common analytic family and
identify the inclusion of its real parameter axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n k j : ℕ} {P : ℕ → Set E} {Q : ℕ → Set F} {f g : ℝ → E}
open Acceleration.Bundle (Sheet get repeatAlong)
open Acceleration.Scalar (Hull embed extend)
variable {ι : Type} {a b : ι} {U : AddSubgroup (E × E)} {V : AddSubgroup (F × F)}
    {x y : ℂ → Hull (Sheet ι E)}



def read (a : ι) (ℓ : E →L[ℝ] ℝ) := Scalar.test (ℓ.comp (get (fun _ => E) a))

theorem read_bound (a : ι) (ℓ : E →L[ℝ] ℝ) : ‖read a ℓ‖ ≤ ‖ℓ‖ :=
  (Scalar.test_norm _).trans ((ℓ.opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Bundle.get_norm _)))

theorem read_real (a : ι) (ℓ : E →L[ℝ] ℝ) (x : Sheet ι E) :
    read a ℓ (embed _ x) = (ℓ (x a):ℂ) := Scalar.test_embed _ _

theorem real_tendsto : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
  simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        (show Set.MapsTo (fun x : ℝ => (x:ℂ)) ({0}ᶜ) ({((0:ℝ):ℂ)}ᶜ) from
          fun x hx => by simpa using hx) :
        Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 0) (𝓝[≠] ((0:ℝ):ℂ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
