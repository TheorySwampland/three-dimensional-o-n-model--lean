module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The raw observable is a bounded test at a fixed external cutoff. Its bound at the occupied radius remains a separate estimate, independent of the cost of changing to that fixed cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution (multiplier ratio_bound)
open QFTInfra.Foundation (Point)
open Lens (View Away light)
open Real (exp log)
open scoped Classical

variable {κ : Type} {F : Frame κ} {c : Point 2} {r R U s ζ B : ℝ}
    {v : View F c r} {M : Model F}

theorem full_price (M : Model F) (hζ : 0 < ζ) (hl : ζ ≤ M.loss) (R : ℝ) (g : Graph) :
    (light M ζ hζ).price R g ≤ M.price R g := by
  have hp : 0 ≤ Model.extent F g R := by
    have hq := gapRate_pos F.ratio.val
    have hg : 0 ≤ g.gap R := Atlas.Gap.nonneg ..
    unfold Model.extent
    positivity
  have hc := M.cost_pos
  have hm := M.mark_pos
  change M.cost^g.word.1*M.mark^Network.Flow.count g.word.2 * exp (ζ*Model.extent F g R) ≤ _
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hl hp))
    (by positivity)

theorem routed (M : Model F) (hs : 0 < s) (hζ : 0 < ζ) (hl : ζ ≤ M.loss)
    (g : Graph) : (light M ζ hζ).price 2 g ≤ multiplier M s 2 * M.price s g := by
  refine (full_price M hζ hl 2 g).trans ?_
  exact (div_le_iff₀ (M.price_pos _ _)).mp ((le_abs_self _).trans (ratio_bound M hs 2 g))

def budget (M : Model F) (s r B ζ : ℝ) :=
  B * exp (ζ*log (2/r)) * multiplier M s 2 ^ 2

variable [Fintype κ] {b : Book κ} {o : F.Tables} {l : Grade.Gain F o} {η : Wide}
    {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)

theorem price (hf : Fit F) (hB : 0 ≤ B) (hs : 0 < s) (hζ : 0 < ζ) (hl : ζ ≤ M.loss)
    (h : ∀ {g u}, Away v M U 2 g → Away v M U 2 u →
      |Lens.linked p v g u| ≤ B * exp (ζ*log (2/r)) *
        ((light M ζ hζ).price 2 g * (light M ζ hζ).price 2 u)) :
    Folded.Weight M s (budget M s r B ζ) (outside p v M U) := by
  refine ⟨outside_measurable ..,?_,outside_order p hf v M U⟩
  intro g u
  have ha := M.price_pos s g
  have hb := M.price_pos s u
  have hm : 0 < multiplier M s 2 := Real.exp_pos _
  by_cases hd : Away v M U 2 g ∧ Away v M U 2 u
  · rw [take p hd.1 hd.2]
    refine (h hd.1 hd.2).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul (routed M hs hζ hl g) (routed M hs hζ hl u)
        ((light M ζ hζ).price_pos _ _).le (mul_pos hm ha).le)
          (mul_nonneg hB (Real.exp_pos _).le)).trans_eq ?_)
    unfold budget
    ring
  change |if Away v M U 2 g ∧ Away v M U 2 u then _ else 0| ≤ _
  rw [ite_eq_right hd,abs_zero,budget]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
