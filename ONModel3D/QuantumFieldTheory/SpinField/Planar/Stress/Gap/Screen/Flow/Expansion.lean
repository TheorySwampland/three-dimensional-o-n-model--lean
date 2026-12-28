module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Derivative
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeVolume

/-!
# Change of the finite-volume weight under a bond phase

The update uses all incident bonds. In the free volume only interior
bonds contribute, and the two endpoints of every tested bond lie inside.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics PhaseDiagram
open scoped InnerProductSpace

variable {Λ Ω : Finset Site} {S : Finset LatticeBond} {d : LatticeBond → ℝ} {C : ℝ}

def action (S : Finset LatticeBond) (d : LatticeBond → ℝ) (t : ℝ)
    (σ : SpinConfiguration 2) (e : LatticeBond) : ℝ :=
  if e ∈ S then betaChi * (XY.re (charge σ e * Circle.exp (t * d e)) - XY.re (charge σ e))
  else 0

theorem ratio_eq (hS : S ⊆ incidentBonds Λ) (d : LatticeBond → ℝ) (t : ℝ)
    (σ : SpinConfiguration 2) :
    ratio S d t σ = Real.exp (∑ e : ↥(incidentBonds Λ), action S d t σ e.val) := by
  rw [ratio, Finset.sum_coe_sort, ← Finset.sum_subset hS
    (f := action S d t σ) (fun _ _ hn => by simp [action, hn])]
  exact congrArg Real.exp (Finset.sum_congr rfl fun _ he => by simp [action, he])

theorem turn_weight (hS : S ⊆ incidentBonds Λ) (d : LatticeBond → ℝ) (t : ℝ)
    (σ : SpinConfiguration 2) {v : ↥(incidentBonds Λ) → Circle}
    {A : ↥(incidentBonds Λ) → ℝ} {ω : ↥Λ → Circle}
    (h : ∀ e : ↥(incidentBonds Λ), e.val ∈ S →
      A e = betaChi ∧ charge σ e.val = XY.bondCharge Λ e ω * v e) :
    ratio S d t σ * XY.angleWeight (XY.bondCharge Λ) A v ω =
      XY.angleWeight (XY.bondCharge Λ) A (v * turn (XY.cut S d Λ) t) ω := by
  rw [ratio_eq hS, XY.angleWeight, XY.angleWeight, ← Real.exp_add, ← Finset.sum_add_distrib]
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  by_cases he : e.val ∈ S
  · rw [action, ite_eq_left he, (h e he).1, (h e he).2, Pi.mul_apply, turn, XY.cut,
      ite_eq_left he, ← mul_assoc]
    ring
  · simp [action, turn, XY.cut, he]

theorem turn_update (hS : S ⊆ incidentBonds Λ) (d : LatticeBond → ℝ) (t : ℝ)
    (σ : SpinConfiguration 2) (η : Pattern 2 Λ) :
    ratio S d t (fillRegion Λ σ η) * QFTModel.ONModel3D.weight betaChi Λ (fun x => (σ x).val) η =
      XY.angleWeight (XY.bondCharge Λ) (fun _ => betaChi)
        (XY.bondPhase Λ σ * turn (XY.cut S d Λ) t) (XY.points ↥Λ η) := by
  rw [XY.weight_eq_angle]
  exact turn_weight hS d t _ (fun e _ => ⟨rfl, charge_fill _ _ _ _⟩)

theorem turn_free (hS : S ⊆ incidentBonds Ω)
    (h : ∀ e ∈ S, e.1 ∈ Ω ∧ target e ∈ Ω) (d : LatticeBond → ℝ) (t : ℝ)
    (σ : SpinConfiguration 2) (η : Pattern 2 Ω) :
    ratio S d t (fillRegion Ω σ η) * QFTModel.ONModel3D.weight betaChi Ω 0 η =
      XY.angleWeight (XY.bondCharge Ω) (XY.freeCoupling betaChi Ω Ω)
        (turn (XY.cut S d Ω) t) (XY.points ↥Ω η) := by
  have hw : QFTModel.ONModel3D.weight betaChi Ω 0 η = XY.angleWeight (XY.bondCharge Ω)
      (XY.freeCoupling betaChi Ω Ω) 1 (XY.points ↥Ω η) :=
    XY.free_weight betaChi (Finset.Subset.refl _) η
  rw [hw, ← one_mul (turn _ _)]
  refine turn_weight hS d t _ ?_
  intro e he
  obtain ⟨ha, hb⟩ := h e.val he
  exact ⟨ite_eq_left ⟨ha,hb⟩, by simp [charge_fill Ω e, XY.bondPhase, XY.outside, ha, hb]⟩

theorem slope_fill (hS : S ⊆ incidentBonds Λ) (d : LatticeBond → ℝ)
    (σ : SpinConfiguration 2) (η : Pattern 2 Λ) :
    probe S d (fillRegion Λ σ η) =
      slope (XY.bondCharge Λ) (fun _ => betaChi) (XY.cut S d Λ)
        (XY.bondPhase Λ σ) (XY.points ↥Λ η) := by
  rw [probe, ← XY.sum_cut_mul hS d
    (fun e => Current.bond betaChi e.2 e.1 (fillRegion Λ σ η))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [bond_im _ e.val, charge_fill Λ e]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
