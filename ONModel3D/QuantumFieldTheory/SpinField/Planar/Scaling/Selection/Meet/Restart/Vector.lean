module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Weak

/-! A reader of finitely many real magnetic windows in both colors.
The output is a private probability vector and no regularity of a
density on the space of magnetic fields is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Vector

open Reference Critical MeasureTheory Recovery.Smooth.Exterior
open UniqueCFT.Report (Law)
open QFTInfra.Foundation

variable {A I : Type} [Fintype A] [Fintype I]
    (f : I → RealTest) (R : (I × Fin 2 → ℝ) → Law A)
    (hR : ∀ a, Continuous (fun x => (R x).mass a))

def read (ω : Field 2) (k : I × Fin 2) := ω (componentTest (N := 2) k.2 (f k.1))

omit [Fintype I] in
theorem continuous : Continuous (read f) :=
  continuous_pi fun k => continuous_eval_const (componentTest (N := 2) k.2 (f k.1))

def reader : Reader A where
  law ω := R (read f ω)
  measurable a := ((hR a).comp (continuous f)).measurable

omit [Fintype I] in
theorem regular : Regular (reader f R hR) := fun a => (hR a).comp (continuous f)

variable (hf : ∀ i x, 1/2 < ‖x‖ → f i x = 0)

include hf in
theorem tight : Tight (reader f R hR) := by
  have hm : Measurable[information (core (1/2))] (read f) := by
    let _ : MeasurableSpace (Field 2) := information (core (1/2))
    apply Measurable.of_eval
    intro k
    refine evaluate (f := componentTest (N := 2) k.2 (f k.1)) fun x hx => ?_
    exact (componentTest_apply (N := 2) k.2 (f k.1) x).trans (by
      rw [hf k.1 x (lt_of_not_ge hx),zero_smul])
  exact fun a => (hR a).measurable.comp hm

theorem sensor_read {S : LatticeFamily} (hS : IsRawField S) (z : Spacing → Spacing)
    (L : ℕ) (σ : SpinConfiguration 2) (i : Site) :
    (sensor (tight f R hR hf) hS z L).read σ i =
      R (fun k => (z (mesh L)).val *
        S (mesh L) σ (Reference.translate i (componentTest (N := 2) k.2 (f k.1)))) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Vector
