module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Joint
import Mathlib.Tactic.Ring

/-! Compare a formal menu to the same real experiment with its scalar
leg functions. A joint kernel gives exactly the product of the two
real conditional averages, without a normalization of the signed law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Menu

open Finset PowerSeries WordJet
open Magnetic.Word.Fold.Relay (discrete)
open scoped Classical

variable {Ω I J : Type} [Fintype I] [Fintype J]

def observed (L : Menu Ω) (x : Ω) := ∑ i, L.w i * discrete (L.p i) (L.g i) x

variable [Fintype Ω] (Q : Model Ω)

theorem observed_mul (L : Menu Ω) (X : Ω → ℝ) :
    Q.mass (L.observed*X) = ∑ i, L.w i * Q.mass (discrete (L.p i) (L.g i) * X) := by
  simp only [Model.mass,observed,Pi.mul_apply,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

theorem mean_observed (P : Kernel Ω I) (f : I → ℝ) :
    Q.mean P (fun i => C (f i)) = C (Q.mass (discrete P f)) := by
  simp only [Model.mean,Model.charge,Model.mass,discrete,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring

theorem mean_pair (P : Kernel Ω I) (T : Kernel Ω J) (f : I → ℝ) (g : J → ℝ) :
    Q.mean (P.join T) (fun z => C (f z.1*g z.2)) =
      C (Q.mass (discrete P f * discrete T g)) := by
  rw [mean_observed]
  have he : discrete (P.join T) (fun z => f z.1*g z.2) = discrete P f * discrete T g := by
    funext x
    simp only [Pi.mul_apply,discrete,Kernel.join,Fintype.sum_prod_type,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Menu
end
