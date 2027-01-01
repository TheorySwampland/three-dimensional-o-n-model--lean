module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Normal

/-! The exterior scan plus the direct ordinary arm is the
unforced term. Each previous emission contributes exactly one
response through a normalized ordinary arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Unroll

open Network Network.Flow Network.Flow.Slot Calibration.High
open BoundedContinuousFunction
open scoped Ring


open Critical
open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)

local notation "W" => Table.Map X.F.Tone
local notation "E" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "τ" => (X.m.a*X.F.ratio.val^3)

set_option maxHeartbeats 800000
set_option maxRecDepth 3000


variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Table.Map X.F.Tone) (x : Mass X.F u) (b : Slot.Line (κ → ℝ))

def source (n : ℕ) : V :=
  (τ⁻¹)^(n+1) • b (↑n+1) + exterior X.F X.h X.o v (direct X n x)

def rear (n : ℕ) : V →ₗ[ℝ] V :=
  ((exterior X.F X.h X.o v).comp ((direct X n).comp (X.c.column η))).toLinearMap

variable {D : Module.End ℝ (κ → ℝ)}

theorem signal (hd : ∀ y, (X.gram v)⁻¹ʳ y = D y) (n : ℕ) :
    coefficient X v x b n = D (source X v x b n +
      ∑ i ∈ range n, rear X v (n-1-i) (coefficient X v x b i)) := by
  rw [normalized,ordinary,hd,map_add (exterior X.F X.h X.o v),map_sum,← add_assoc]
  rfl

variable {n : ℕ}
    (front : ℕ → ℕ → (κ → ℝ) →ₗ[ℝ] ℝ) (value : ℕ → ℝ)
    (P : ℕ → (κ → ℝ) →L[ℝ] G) (L : G →ₗ[ℝ] ℝ)

theorem account (hd : ∀ y, (X.gram v)⁻¹ʳ y = D y)
    (hv : ∀ k < n,
      value k = value (k+1) + front k 0 (D (source X v x b k)))
    (hf : ∀ k < n, ∀ i < k, ∀ y,
      front i (k-1-i) y =
        front i (k-i) y + front k 0 (D (rear X v (k-1-i) y)))
    (hp : ∀ i < n, ∀ y, L (template X P (n-1-i) y) = front i (n-1-i) y) :
    value 0 = value n + L (Stream.emit X P v n (x,b)) := by
  rw [emit,map_sum]
  refine (sum_steps value front _ (fun _ => rear X v) D _ hv hf
    (fun j _ => signal X v x b hd j)).trans ?_
  exact congrArg (value n + ·) (sum_congr rfl fun i hi => (hp i (mem_range.mp hi) _).symm)

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
