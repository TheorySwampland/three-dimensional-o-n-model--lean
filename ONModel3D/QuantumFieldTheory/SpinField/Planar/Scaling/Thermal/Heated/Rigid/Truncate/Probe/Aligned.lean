module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Power

/-! The aligned boundary dominates every prediction moment of a neutral word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe

open Critical Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction
open Detect (Row freeCube)
open Length.Weak (level level_pos)
open Panel (Point)
open scoped BigOperators

variable {β D N : ℝ} {ν : Collision.State} {m n p r R : ℕ}

open StatisticalMechanics.PhaseDiagram.XY
open Detect (gibbsAverage)
open Panel (Rep cap word)
open Heat (cosine)

variable {A : ℝ} {X : Observable} {q : Charge Site}

theorem high_uniform (hp : 0 < p)
    (h : ∀ σ, |gibbsAverage β (box (R-1)) X σ| ≤ A) :
    high β p X R ≤ A := by
  have hA := (abs_nonneg _).trans (h (exterior 0))
  refine le_of_pow_le_pow_left₀ hp.ne' hA ?_
  rw [high_pow β hp]
  refine (integral_mono_of_nonneg (.of_forall fun _ => pow_nonneg (abs_nonneg _) _)
    (integrable_const (A^p)) ?_).trans_eq (by simp)
  exact .of_forall fun σ => pow_le_pow_left₀ (abs_nonneg _) (h σ) p

theorem wall_part (hβ : 0 ≤ β) {Q : Charge ↥(box (R-1))}
    (he : ∀ z : Site → Circle, q z = Q (fun i => z i.val)) (j : Fin 2)
    (σ : SpinConfiguration 2) :
    |gibbsAverage β (box (R-1)) (part q j) σ| ≤
      readings (plusLaw β (box (R-1))) (observe (chargeTest Q 1)) := by
  obtain ⟨z,hz⟩ := part_test he j
  rw [hz]
  let F := observe (chargeTest Q z)
  change |∫ τ, F τ ∂(updateLaw β (box (R-1)) σ).toMeasure| ≤ _
  rw [integral_updateLaw]
  exact Infrared.Endpoint.charge hβ _ z σ

theorem high_charge (hβ : 0 ≤ β) (hp : 0 < p) (hR : 2*r+1 ≤ R) (h : Rep r n q) :
    high β p (cosine q) R ≤ cap β R q := by
  obtain ⟨b,rfl⟩ := h
  let f : Point r → ↥(box (R-1)) := fun z => ⟨z.val,Cut.box_subset (by omega) z.property⟩
  refine high_uniform hp fun σ =>
    (wall_part (Q := word f b) (q := word Subtype.val b) hβ ?_ 0 σ).trans_eq ?_
  · intro z
    rw [Panel.word,Panel.word,Exterior.signal_apply,Exterior.signal_apply]
    rfl
  exact (Exterior.reading (f ∘ b.1) (f ∘ b.2) (plusLaw β _)).symm

theorem read_charge {l : Observable → ℝ} (hβ : 0 ≤ β) (hp : 0 < p) (hR : 2*r+1 ≤ R)
    (hN : 0 ≤ N) (hb : Strong β p l R N) (h : Rep r n q) :
    |l (cosine q)| ≤ N * cap β R q :=
  (hb _ (cosine q).continuous (h.local.mono (by omega) |>.part 0)).trans
    (mul_le_mul_of_nonneg_left (high_charge hβ hp hR h) hN)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe
