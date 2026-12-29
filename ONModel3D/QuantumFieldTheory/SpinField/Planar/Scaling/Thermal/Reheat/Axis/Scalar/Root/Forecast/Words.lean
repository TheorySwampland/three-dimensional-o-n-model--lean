module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Quadrature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic.Stationary
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The moving-point readings determine all separated exterior
words after integration. Consequently the local radial tests need
no additional approximation data once the Gibbs bound is known. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open Contact (innerRadius project ScalarTest)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Exterior)
open Planar.Recovery (location)
open Infrared.Moving (sample scaledMesh scaledUnit word)
open Stress.Shear.Net (Space localSpace)
open Stress.Shear.Net.Window (raw)
open Infrared.Moving (unitLaw)
open FirstZero.Ball (integrate)
open Critical.Interaction
open scoped InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {D η c C Δ ε : ℝ} {X : ℕ → Table} {F : Entries}

theorem words (hS : IsRawField S) (ha : Vanishing a) (h : Samples b a z X F D) :
    Words hS b a z X F := by
  intro i j A hA
  obtain ⟨H,hH,hd⟩ := dominated h.reads ha i j hA
  have he := h.tests.and (Tendsto.eventually_le_const zero_lt_one ha)
  have hm : ∀ᶠ k in atTop, AEStronglyMeasurable (weighted b a z X i j A k) volume :=
    he.mono fun k hk =>
      (quadrature hS (b k) hk.2 (z k) (hk.1 i j).continuous A).1.aestronglyMeasurable
  have hb : ∀ᶠ k in atTop, ∀ᵐ x ∂volume, ‖weighted b a z X i j A k x‖ ≤ H x :=
    hd.mono fun _ hk => Eventually.of_forall hk
  have ht := tendsto_integral_filter_of_dominated_convergence H hm hb hH
    (Eventually.of_forall (pointwise h.reads ha i j hA))
  unfold integrate
  simp only [mul_assoc ((Real.sqrt 2)^A.n),integral_const_mul]
  refine (ht.const_mul ((Real.sqrt 2)^A.n)).congr' ?_
  exact he.mono fun k hk => (quadrature hS (b k) hk.2 (z k) (hk.1 i j).continuous A).2.symm

theorem measured (hS : IsRawField S) (h : Realization S b a z Q)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hs : Scales Q Δ) (g : Infrared.Moving.Chart (unitLaw Q) (componentKernel Q) Δ)
    (hD : 0 < D) (hX : Samples b a z X F D) (i j : Fin 3)
    (he : Sphere.Scaled Δ (fun n l y => F n l y i j)) :
    Curl.Dyadic.Measured g (fun n l y => F n l y i j) :=
  (ordinary hS h hg hη hc hC hs g.regular hD hX (words hS h.fine hX) i j).measured g he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
