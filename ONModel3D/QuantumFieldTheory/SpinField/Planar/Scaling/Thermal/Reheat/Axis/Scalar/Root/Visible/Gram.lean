module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Probe
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Schwarz
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Expansion
import Mathlib.Tactic.Ring

/-! A moving magnetic tuple whose physical limit has strictly
positive distinct times approaches its fixed rounded probe in
the reflected square. Only correlations at separated points enter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open Critical.Rotation (chart_injective mirrorPair)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open Plate.Lattice (negative square polynomial)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
local notation "θ" => axisReflection 0 0

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}

open Plate.Lattice (position_reflect continuous_reflect square_sub)

def cross (b : Length.Band) (X Y : Ω → ℝ) :=
  ∫ σ, X σ * Y (σ ∘ θ) ∂(XY.freeState b).toMeasure

def draw (z : Spacing) {n : ℕ} (l : Fin n → Fin 2) (w : Fin n → Site) (σ : Ω) :=
  z.val ^ n * ∏ j, (σ (θ (w j))).val (l j)

theorem continuous_draw (z : Spacing) {n : ℕ} (l : Fin n → Fin 2) (w : Fin n → Site) :
    Continuous (draw z l w) :=
  continuous_const.mul (continuous_spinProduct (N := 2) l fun j => θ (w j))

theorem draw_gram (h : Realization S b a z Q) (hS : IsRawField S) (p : Probe)
    {x y : ℕ → Fin p.n → Site}
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 p.position))
    (hy : Tendsto (fun k => position (a k) ∘ y k) atTop (𝓝 p.position)) :
    Tendsto (fun k => cross (b k) (draw (z k) p.label (x k)) (draw (z k) p.label (y k)))
      atTop (𝓝 (Equator.Magnetic.kernel Q (p.n+p.n) (Fin.append p.label p.label)
        (mirrorPair 0 p.position p.position))) := by
  let X (k : ℕ) := Fin.append (θ ∘ x k) (y k)
  have hX : Tendsto (fun k => position (a k) ∘ X k) atTop
      (𝓝 (mirrorPair 0 p.position p.position)) := by
    refine tendsto_pi_nhds.mpr (Fin.addCases (fun j => ?_) (fun j => ?_))
    · simp only [Function.comp_apply,X,mirrorPair,Fin.append_left,position_reflect]
      exact (coordinateFieldMirror 0).reflect.continuous.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mp hx j)
    · simpa only [Function.comp_apply,X,mirrorPair,Fin.append_right] using
        tendsto_pi_nhds.mp hy j
  have ht := h.moving hS (Fin.append p.label p.label)
    (chart_injective (p.positive.pair p.positive)) hX
  refine ht.congr fun k => ?_
  dsimp only [X]
  erw [spinMoment_append (N := 2)]
  rw [pow_add,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have he (x : Site) : σ (θ (θ x)) = σ x :=
    congrFun (Plate.Lattice.reflect_involutive σ) x
  simp only [draw,Function.comp_apply,he]
  ring

theorem cross_smul (b : Length.Band) (s t : ℝ) (U V : Ω → ℝ) :
    cross b (s • U) (t • V) = (s*t)*cross b U V := by
  unfold cross
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ =>
    mul_mul_mul_comm s _ t _)

theorem poly (a z : Spacing) (c : Probe →₀ ℝ) :
    polynomial a z c = Finsupp.linearCombination ℝ
      (fun p : Probe => draw z p.label (Collision.cell a ∘ p.position)) c := by
  funext σ
  simp only [polynomial,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Plate.Lattice.value,draw,Function.comp_apply]

theorem poly_atom (a z : Spacing) (p : Probe) (s : ℝ) :
    polynomial a z (Finsupp.single p s) = s • draw z p.label (Collision.cell a ∘ p.position) := by
  rw [poly,Finsupp.linearCombination_single]

theorem draw_limit (h : Realization S b a z Q) (hS : IsRawField S) (p : Probe)
    {x : ℕ → Fin p.n → Site} {r : ℕ → ℝ} {s : ℝ}
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 p.position))
    (hr : Tendsto r atTop (𝓝 s)) :
    Tendsto (fun k => square (b k) (r k • draw (z k) p.label (x k) -
      polynomial (a k) (z k) (Finsupp.single p s))) atTop (𝓝 0) := by
  let y (k : ℕ) := Collision.cell (a k) ∘ p.position
  have hy : Tendsto (fun k => position (a k) ∘ y k) atTop (𝓝 p.position) :=
    Equator.Magnetic.rounded_limit h.fine tendsto_const_nhds
  have h₁ := (hr.mul hr).mul (draw_gram h hS p hx hx)
  have h₂ := (draw_gram h hS p hy hy).const_mul (s*s)
  have h₃ := ((hr.mul_const s).mul (draw_gram h hS p hx hy)).const_mul 2
  have ht := (h₂.sub h₃).add h₁
  rw [show ∀ x : ℝ, s*s*x - 2*(s*s*x) + s*s*x = 0 from fun x => by ring] at ht
  refine ht.congr fun k => ?_
  rw [poly_atom]
  let U := draw (z k) p.label (x k)
  let V := draw (z k) p.label (y k)
  have hc : Continuous (r k • U) := continuous_const.mul (continuous_draw _ _ _)
  have hd : Continuous (s • V) := continuous_const.mul (continuous_draw _ _ _)
  have he := (eq_add_of_sub_eq (square_sub (b k) hc hd)).symm
  change cross (b k) (s • V) (s • V) - 2*cross (b k) (r k • U) (s • V) +
    cross (b k) (r k • U) (r k • U) = _ at he
  rw [cross_smul,cross_smul,cross_smul] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible
end
