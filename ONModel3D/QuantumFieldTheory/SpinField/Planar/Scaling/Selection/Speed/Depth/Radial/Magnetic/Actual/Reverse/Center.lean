module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Forecast

/-! Compute the prescribed detector component of the reverse solution.
The reverse source contributes a known offset to the forward solve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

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

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N s : ℕ} {K : Channel (width r) A} {κ : ℝ} {q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : Detector A X) (hN : D.sites ⊆ box N) (hs : N ≤ s)

/-- Apply a signed finite row to the measured coordinates. -/
def center : Row A s →ₗ[ℝ] X where
  toFun F := ∑ x : Word A N, F (lift hs (Sensor.point x)) • D.test (project hN x)
  map_add' _ _ := by simp only [LinearMap.add_apply,add_smul,sum_add_distrib]
  map_smul' _ _ := by
    simp only [LinearMap.smul_apply,RingHom.id_apply,smul_eq_mul,smul_sum,mul_smul]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem center_apply (F : Row A s) :
    center D hN hs F = ∑ x : Word A N, F (lift hs (Sensor.point x)) • D.test (project hN x) := rfl

theorem feedback_center (o T : ℕ) (Y : ∀ i, Hilbert (q i)) :
    center D hN hs (backward (predict hc hκ hq s) (feedback hc hκ hq s Y) (o+T) o) =
    Forward.read o T (Forward.detector hc hκ hq hs D hN o) Y := by
  rw [center_apply,Forward.read]
  simp only [on_word,Nat.add_sub_cancel_left,sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Forward.detector,LinearMap.comp_apply,Sensor.vector_apply]
  rfl

def law (s n : ℕ) (Y : ∀ i, Hilbert (q i)) (S : ℕ → Row A s) (j : ℕ) :=
  backward (predict hc hκ hq s) (feedback hc hκ hq s Y+S) n j

def offset (o T : ℕ) (S : ℕ → Row A s) :=
  center D hN hs (backward (predict hc hκ hq s) S (o+T) o)

theorem law_center (o T : ℕ) (Y : ∀ i, Hilbert (q i)) (S : ℕ → Row A s) :
    center D hN hs (law hc hκ hq s (o+T) Y S o) =
      Forward.read o T (Forward.detector hc hκ hq hs D hN o) Y + offset hc hκ hq D hN hs o T S := by
  rw [law,backward_add,map_add,feedback_center,offset]

theorem law_terminal (n : ℕ) (Y : ∀ i, Hilbert (q i)) (S : ℕ → Row A s) :
    law hc hκ hq s n Y S n = 0 := backward_terminal _ _ _

theorem law_mass (n : ℕ) (Y : ∀ i, Hilbert (q i)) {S : ℕ → Row A s} (hS : ∀ j, S j 1 = 0)
    (j : ℕ) : law hc hκ hq s n Y S j 1 = 0 := by
  refine backward_zero _ _ _ (predict_one _ _ _ _) (fun i => ?_) n j
  rw [Pi.add_apply,LinearMap.add_apply,feedback_one,hS,add_zero]

theorem law_step {j n : ℕ} (hj : j < n) (Y : ∀ i, Hilbert (q i)) (S : ℕ → Row A s)
    (f : Test A s) :
    law hc hκ hq s n Y S j f =
      feedback hc hκ hq s Y j f + S j f +
        law hc hκ hq s n Y S (j+1) (predict hc hκ hq s j f) := by
  rw [law,backward_step _ _ hj,Pi.add_apply,LinearMap.add_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
end
