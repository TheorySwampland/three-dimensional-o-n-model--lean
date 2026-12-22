module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Graph.Integrate
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Background
import Mathlib.Tactic.Abel

/-! Return from sum and difference orientations to physical copies.
The sum orientation is fixed in the event, the single-site statistic,
and the simultaneous reversal of all the odd-tuple segments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Graph

open Bridge Bridge.Orientation Bridge.Switch Bridge.Arm StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E]

def coefficient (g : Bridge.Graph I E) (A : XY.Charge I) : ℝ :=
  fourier g.charge g.coupling A

def source (a c : I) (X : List I) : XY.Charge I :=
  evaluation a * evaluation c * (labels (Trail.sources X) / labels (Trail.sinks X))^2

def event (g : Bridge.Graph I E) (a b c d : I) : ℝ :=
  (coefficient g (evaluation a / evaluation b) * coefficient g (evaluation c / evaluation d) +
   coefficient g (evaluation a / evaluation d) * coefficient g (evaluation c / evaluation b) -
   coefficient g (four a c b d)) / 2

local macro "balance" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_div,ofMul_mul,ofMul_pow,ofMul_inv]
             abel))

variable (g : Bridge.Graph I E) (a b c d : I)

theorem dipoles :
    Mass g g.coupling (fun k => orient k (four a c b d) * orient k (four a d b c))
      (coefficient g (evaluation a / evaluation b) * coefficient g (evaluation c / evaluation d)) := by
  have h := Mass.fourier_product g g.nonneg (evaluation a / evaluation b)
    (evaluation c / evaluation d)
  rw [show evaluation a / evaluation b * (evaluation c / evaluation d) = four a c b d by
    unfold four; balance, show evaluation a / evaluation b / (evaluation c / evaluation d) =
      four a d b c by unfold four; balance] at h
  exact h

theorem turned_mass (X : List I) :
    Mass g g.coupling (fun k =>
      orient k (four a c b d) * orient k (Trail.turned a b c d X))
      (coefficient g (source a c X) * coefficient g (source b d X)) := by
  have h := Mass.fourier_product g g.nonneg (source a c X) (source b d X)⁻¹
  rw [show source a c X * (source b d X)⁻¹ = four a c b d by
    unfold source four; balance, show source a c X / (source b d X)⁻¹ =
      Trail.turned a b c d X by unfold source Trail.turned; balance, Current.fourier_inv] at h
  exact h

theorem collect_mass (x : I) :
    Mass g g.coupling (fun k => orient k (four a c b d) * orient k (collect a b c d x))
      (coefficient g (four a c x x) * coefficient g (four b d x x)) := by
  have h := Mass.fourier_product g g.nonneg (four a c x x) (four b d x x)⁻¹
  rw [show four a c x x * (four b d x x)⁻¹ = four a c b d by unfold four; balance,
    show four a c x x / (four b d x x)⁻¹ = collect a b c d x by
      unfold four collect; balance, Current.fourier_inv] at h
  exact h

variable [DecidableEq I] (loc : I ↪ Site)

def fixed (k : List (I × I)) : (Sample → ℝ) →ₗ[ℝ] ℝ :=
  orient k (four a c b d) • Mark.functional loc a b c d k

theorem fixed_mono (k : List (I × I)) : Monotone (fixed a b c d loc k) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Mark.functional_mono loc a b c d k h)
    (orient_nonneg _ _)

theorem event_mass :
    Mass g g.coupling (fun k => fixed a b c d loc k 1) (event g a b c d) := by
  have hp := dipoles g a b c d
  have hq := dipoles g a d c b
  rw [show four a c d b = four a c b d by unfold four; rw [mul_comm (evaluation d)],
    show four a b d c = four a b c d by unfold four; rw [mul_comm (evaluation d)]] at hq
  have hr := Mass.fourier_single g g.nonneg (four a c b d)
  unfold event coefficient
  rw [div_eq_inv_mul]
  refine (((hp.add hq).sub hr).const_mul _).congr ?_
  intro k
  rw [fixed,LinearMap.smul_apply,smul_eq_mul,Mark.functional_total]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Graph
end
