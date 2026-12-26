module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Mean.Basic
import Mathlib.Tactic.FieldSimp

/-! A three-layer insertion with two different vertical doses. The
measure is the product of three Haar laws, and the normalizing factor
contains only the uncoupled horizontal partition functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram

abbrev Triple (I : Type) := (I → Circle) × Sample I

variable {I E : Type}

def pack (I : Type) : Triple I →* (Node × I → Circle) where
  toFun z := layers z.1 z.2.1 z.2.2
  map_one' := by funext x; rcases x with ⟨_ | (_ | _), i⟩ <;> rfl
  map_mul' _ _ := by funext x; rcases x with ⟨_ | (_ | _), i⟩ <;> rfl

abbrev law (I : Type) [Fintype I] :=
  (XY.product I).prod ((XY.product I).prod (XY.product I))

theorem pack_preserving (I : Type) [Fintype I] :
    MeasurePreserving (pack I) (law I) (XY.product (Node × I)) := by
  have : (law I).IsHaarMeasure := Measure.prod.instIsHaarMeasure (XY.product I)
    ((XY.product I).prod (XY.product I))
  apply MonoidHom.measurePreserving
  · apply continuous_pi
    rintro ⟨_ | (_ | _), i⟩
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd.snd
    · exact (continuous_apply i).comp continuous_snd.fst
  · intro z
    refine ⟨(fun i => z (none, i), fun i => z (some true, i), fun i => z (some false, i)), ?_⟩
    funext x
    rcases x with ⟨_ | (_ | _), i⟩ <;> rfl
  · simp

def phase (P Q T : XY.Charge I) (z : Triple I) : Circle :=
  P z.1 * (Q z.2.1 * T z.2.2)

theorem continuous_phase (P Q T : XY.Charge I) : Continuous (phase P Q T) :=
  ((map_continuous P).comp continuous_fst).mul
    (((map_continuous Q).comp continuous_snd.fst).mul ((map_continuous T).comp continuous_snd.snd))

variable [Fintype E] (g : Graph I E)

def horizontal (z : Triple I) : ℝ := XY.angleWeight g.charge g.coupling 1 z.1 * weight g z.2

theorem continuous_horizontal : Continuous (horizontal g) :=
  ((XY.continuous_angleWeight _ _ _).comp continuous_fst).mul
    ((continuous_weight g).comp continuous_snd)

variable [Fintype I]

theorem pack_weight (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (z : Triple I) :
    XY.angleWeight (star g v w hv hw).charge (star g v w hv hw).coupling 1 (pack I z) =
      tilt v (z.1, z.2.1) * (tilt w (z.1, z.2.2) * horizontal g z) := by
  simp only [horizontal, weight, XY.angleWeight, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_option, Fintype.sum_bool, Pi.one_apply, mul_one, tilt, ← Real.exp_add]
  rw [add_comm, add_assoc]
  apply congrArg Real.exp
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl)
  · change 2 * v i * XY.re (z.1 i / z.2.1 i) = v i * (2 * XY.re (z.1 i / z.2.1 i))
    ring
  · change 2 * w i * XY.re (z.1 i / z.2.2 i) = w i * (2 * XY.re (z.1 i / z.2.2 i))
    ring

def average (v w : I → ℝ) (f : Triple I → Circle) : ℝ :=
  (vacuum g 1 ^ 3)⁻¹ * ∫ z, XY.re (f z) * tilt v (z.1, z.2.1) *
    (tilt w (z.1, z.2.2) * horizontal g z) ∂law I

theorem average_eq (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (P : XY.Charge (Node × I)) :
    vacuum (star g v w hv hw) 1 / vacuum g 1 ^ 3 *
      XY.fourier (star g v w hv hw).charge (star g v w hv hw).coupling P =
        average g v w (fun z => P (pack I z)) := by
  let G := star g v w hv hw
  let F (x : Node × I → Circle) := XY.re (P x) * XY.angleWeight G.charge G.coupling 1 x
  have hc : Continuous F :=
    (XY.continuous_re.comp (map_continuous P)).mul (XY.continuous_angleWeight _ _ _)
  have hp := pack_preserving I
  have ht : (∫ x, F x ∂XY.product (Node × I)) = ∫ z, F (pack I z) ∂law I := by
    rw [← hp.map_eq, integral_map hp.aemeasurable hc.aestronglyMeasurable]
  change vacuum G 1 / vacuum g 1 ^ 3 *
    ((∫ x, F x ∂XY.product (Node × I)) / XY.partition G.charge G.coupling 1) = _
  have hz : vacuum G 1 = XY.partition G.charge G.coupling 1 := by rw [vacuum, Graph.weaken_one]
  rw [← hz, div_mul_eq_mul_div, mul_div_cancel₀ _ (vacuum_pos G 1).ne', ht,
    div_eq_inv_mul, average]
  refine congrArg (_ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
  simp only [F, G, pack_weight, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star
end
