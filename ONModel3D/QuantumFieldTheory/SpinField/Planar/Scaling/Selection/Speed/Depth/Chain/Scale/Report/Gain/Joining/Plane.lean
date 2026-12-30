module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Stationary
import Mathlib.Tactic.Linarith

/-! The reflected inequality on the initial letter field. The extra half
cell separates every test from the reflecting plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open MeasureTheory Reference Carrier Reflect.Readout
open Meet.Restart Tagged.Omit
open Recovery.Smooth.Exterior
open Recovery.Letter.Restart.Symmetry (Group3)
open Critical QFTInfra.Foundation

def side (l : ℕ) : Set (Point 2) := core ((l:ℝ) - 1/2)

def other (l : ℕ) (f : Window (side l)) : SpinTest 2 :=
  Reference.translate (pole l) (spatial flip.1 (internal flip.2 f.val))

/-- Only the closed smaller ball strictly on the near side is tested. -/
def Mirrors (μ : FieldLaw 2) : Prop :=
  ∀ l : ℕ, 0 < l → Reflection.Positive μ (fun f : Window (side l) => f.val) (other l)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {U : Reader A} {β : Group3 →* Equiv.Perm A} {μ : FieldLaw 2}

theorem reflected_draw (hU : Tight U) (hu : Turns β U) (hm : Mirrors μ)
    (ht : Homogeneous (U.sensor.draw μ)) : Reflected (U.sensor.draw μ) β := by
  intro r l f hf hl hs
  have hz := hf.shift (pole l)
  have hside : Measurable[information (side l)] (value U.sensor f) := by
    refine value_local hU hf fun i hi x hx => ?_
    have hh := Metric.mem_closedBall.mp hx
    rw [dist_eq_norm] at hh
    have hr := (Ball.norm_origin i).trans_le (mem_box_norm.mp hi)
    have hh' : (r:ℝ)+1 ≤ l := by exact_mod_cast hl
    change ‖x‖ ≤ (l:ℝ) - 1/2
    linarith only [hh,hr,hh',norm_le_norm_sub_add x (Ball.origin i)]

  have he : ∫ ω, value U.sensor f ω ∂μ.toMeasure =
      ∫ ω, value U.sensor (f ∘ Reference.shift (pole l)) ω ∂μ.toMeasure := by
    rw [value_mean U.sensor hf,value_mean U.sensor hz,hf.expect_shift ht]
  have hh := mirror_mean (hm l (by omega)) (value_memLp U hf μ) (value_memLp U hz μ)
    (fun ω => by
      have ha := value_unit U.sensor hf ω
      exact (abs_of_nonneg ha.1).trans_le ha.2)
  have hq : (expect (U.sensor.draw μ) f)^2 ≤ expect (U.sensor.draw μ) (paired l f) := by
    rw [← value_mean U.sensor hf,paired,Joining.pair U.sensor μ hf hz (pole_separate hl)]
    refine hh ?_ he
    obtain ⟨F,hF,h⟩ := hside.exists_eq_measurable_comp
    refine ⟨F,hF,h,?_⟩
    funext ω
    rw [← value_translate U hf,← hu.value hf hs flip,h]
    rfl
  exact Real.le_sqrt_of_sq_le hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
