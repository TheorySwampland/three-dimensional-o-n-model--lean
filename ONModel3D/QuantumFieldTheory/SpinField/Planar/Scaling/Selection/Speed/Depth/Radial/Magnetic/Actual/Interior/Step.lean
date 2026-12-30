module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Rate
import Mathlib.Tactic.Abel

/-! For an already given pair of rows and potentials, measure the
critical component by telescoping the reverse equation on a subwindow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp log)
open Reverse (normAt lift center predict Test)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N s : ℕ} {K : Channel (width r) A} {κ : ℝ} {q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
variable {n t j : ℕ} {F : ℕ → Reverse.Row A s} {V : ℕ → ∀ r, Word A r → ℝ}

def charge (s : ℕ) (V : ℕ → ∀ r, Word A r → ℝ) (j : ℕ) : Reverse.Row A s where
  toFun f := pairing hc (positive (hq j) hκ) s f (energy (V j) (Tree.combine s r))
  map_add' f g := by
    rw [← sub_neg_eq_add,Feedback.pairing_sub,← neg_one_smul ℝ g,Feedback.pairing_smul,
      neg_one_mul,sub_neg_eq_add]
  map_smul' c f := Feedback.pairing_smul hc _ s f c _

def defect (F : ℕ → Reverse.Row A s) (V : ℕ → ∀ r, Word A r → ℝ) (j : ℕ) : Reverse.Row A s :=
  F j-(F (j+1)).comp (predict hc hκ hq s j)-charge hc hκ hq s V j

theorem step (F : ℕ → Reverse.Row A s) (V : ℕ → ∀ r, Word A r → ℝ)
    (j : ℕ) (f : Test A s) :
    F j f = F (j+1) (predict hc hκ hq s j f)+
      defect hc hκ hq F V j f+charge hc hκ hq s V j f := by
  rw [defect,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply]
  abel

theorem shifted (F : ℕ → Reverse.Row A s) (V : ℕ → ∀ r, Word A r → ℝ) (j i : ℕ) :
    defect hc hκ (fun u => hq (j+u)) (fun u => F (j+u)) (fun u => V (j+u)) i =
      defect hc hκ hq F V (j+i) := rfl

theorem telescope (F : ℕ → Reverse.Row A s) (V : ℕ → ∀ r, Word A r → ℝ)
    (h : N ≤ s) (f : Test A N) (t : ℕ) :
    F 0 (lift h f) -
      ∑ i ∈ range t, charge hc hκ hq s V i (Spatial.clipped hc hκ hq h f i) =
    F t (Spatial.clipped hc hκ hq h f t) +
      ∑ i ∈ range t, defect hc hκ hq F V i (Spatial.clipped hc hκ hq h f i) := by
  induction t with
  | zero => rw [sum_range_zero,sum_range_zero,sub_zero,add_zero]; rfl
  | succ t ih =>
    have he : predict hc hκ hq s t (Spatial.clipped hc hκ hq h f t) =
        Spatial.clipped hc hκ hq h f (t+1) := rfl
    rw [sum_range_succ,sum_range_succ,← sub_sub,ih,
      step hc hκ hq F V t (Spatial.clipped hc hκ hq h f t),he]
    abel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : Detector A X) (hN : D.sites ⊆ box N) (hs : N ≤ s)

theorem tested {C : ℝ}
    (h : ∀ x : Word A N, |F 0 (lift hs (Sensor.point x)) -
      ∑ i ∈ range t, charge hc hκ hq s V i (Spatial.clipped hc hκ hq hs (Sensor.point x) i)| ≤ C) :
    ‖center D hN hs (F 0) - ∑ i ∈ range t, Sensor.vector hc hκ hq hs D hN i (V i)‖ ≤
      C*Sensor.weight D hN := by
  rw [Reverse.center_apply]
  simp_rw [Sensor.vector_apply]
  rw [sum_comm,← sum_sub_distrib,Sensor.weight,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sum_smul,← sub_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior
end
