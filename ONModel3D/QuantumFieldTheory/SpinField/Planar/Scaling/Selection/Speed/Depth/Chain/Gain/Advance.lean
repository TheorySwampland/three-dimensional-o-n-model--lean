module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Color.Output

/-! Signed rows return to the same space after projecting the
coarse derivative. A discrepancy at the parent costs its own
reference first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical Filter MeasureTheory Stress
open Stress.Fixed (Observable)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open UniqueCFT.Report (Law)
open NonGaussian (betaChi)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
open StatisticalMechanics

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {ν : State} {ψ : RealTest} {f : I → RealTest}
    {R : Tag.Vector I → Law A} {e : Tag.Gain}
    {freq δ z t η : ℝ} {g : J → RealTest} {l m : ℕ}
    {P : Sensor (A × Tag.Bits) 0 l}

def size (l : ℕ) (V : Ω → A → ℝ) :=
  ∫ σ, ∑ a, |V σ a| ∂(freeCube (reference l)).toMeasure

theorem size_nonneg (l : ℕ) (V : Ω → A → ℝ) : 0 ≤ size l V :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem size_le (l : ℕ) {V W : Ω → A → ℝ}
    (hv : ∀ a, Continuous fun σ => V σ a) (hw : ∀ a, Continuous fun σ => W σ a) :
    size l V ≤ size l W + size l (V-W) := by
  have hi (U : Ω → A → ℝ) (hu : ∀ a, Continuous fun σ => U σ a) :
      Integrable (fun σ => ∑ a, |U σ a|) (freeCube (reference l)).toMeasure :=
    (continuous_finsetSum _ fun a _ => (hu a).abs).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hw' := hi W hw
  have hx := hi (V-W) (fun a => (hv a).sub (hw a))
  unfold size
  rw [← integral_add hw' hx]
  refine integral_mono (hi V hv) (hw'.add hx) fun σ => ?_
  simp only [Pi.sub_apply,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    have h := abs_add_le (W σ a) (V σ a - W σ a)
    rwa [add_comm (W σ a),sub_add_cancel] at h

structure Tangent (l : ℕ) (V : Ω → A × Tag.Bits → ℝ) : Prop where
  continuous : ∀ a, Continuous (fun σ => V σ a)
  support : ∀ a, DependsOn (fun σ => V σ a) (box l : Set Site)
  zero : ∀ σ, ∑ a, V σ a = 0
  color : Private.Colored V

variable {V W : Ω → A × Tag.Bits → ℝ}

theorem Tangent.velocity (h : Tangent l V) : Velocity l V (size l V) :=
  ⟨h.continuous,h.support,h.zero,h.color.vector h.continuous h.support,le_rfl⟩

def advance (m : ℕ) (K : Site → Word A m → Law A) {l : ℕ} (P : Sensor A 0 l)
    (V : Ω → A → ℝ) :=
  Private.wall (combine m l) (Private.output m K P V)

theorem Tangent.advance (hv : Tangent l V) (hl : 1 ≤ l) (ha : Tag.Aligned l P.read)
    (hp : ∀ i a, Continuous fun σ => (P.read σ i).mass a)
    (ψ : RealTest) (f : I → RealTest) (R : Tag.Vector I → Law A) (e : Tag.Gain)
    (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ) :
    Tangent (combine m l) (Gain.advance m (Mask.update ψ f R e freq g m z t) P V) := by
  let K := Mask.update ψ f R e freq g m z t
  have hc := Private.output_continuous K hp hv.continuous
  have hs := Private.output_support K P hv.support
  have hz := Private.output_zero K P hv.zero
  have hL : 1 ≤ combine m l := by unfold combine; omega
  exact ⟨Private.wall_continuous hc,Private.wall_support hL hc hs,Private.wall_zero hc hz,
    (hv.color.output ha ψ f R e freq g m z t).wall hc _⟩

theorem Shrinks.step (h : Shrinks ν ψ f R e freq δ g m z t η)
    (hr : Tag.Ready ν (1/2) 2 g m z t l) (ha : Admissible ν ψ e freq δ P)
    (hp : ∀ i a, Continuous fun σ => (P.read σ i).mass a) (hv : Tangent l V)
    (hw : ∀ a, Continuous fun σ => W σ a) :
    let K := Mask.update ψ f R e freq g m z t
    size (combine m l) W ≤ η*size l V + size (combine m l) (W-advance m K P V) := by
  intro K
  have hu := hv.advance hr.radius ha.1 hp ψ f R e freq g m z t
  exact (size_le _ hw hu.continuous).trans (add_le_add (h hr ha hp hv.velocity) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
