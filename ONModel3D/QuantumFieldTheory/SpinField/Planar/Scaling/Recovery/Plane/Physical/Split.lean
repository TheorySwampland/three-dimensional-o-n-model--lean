module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Separable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical

/-! Split windows, a scalar commutant and separability on the physical plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Physical


open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open scoped Topology

open UniqueCFT.Entropy
open Lower.Splitting (Product rep)
open Cone.Physical (translation_vacuum translation_time spatial zero_energy)


variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)

include hS ha hl hn he

local notation "H" => Hilbert hν (nested_le U hW) (ht.mono_left hu)

variable (hf : Lower.Duality.FilterEstimate hν)
include hf

theorem tensor {D E : Set ℂ} (hd : IsOpen D) (hn' : D.Nonempty) (hE : IsOpen E)
    (hb : Bornology.IsBounded E) (hi : closure D ⊆ E) :
    ∃ e : H ≃ₗᵢ[ℂ] Product H, ∀ a ∈ N D, ∀ b ∈ (N E).commutant,
      ∀ x, e (a (b x)) = rep a b (e x) :=
  Lower.Surface.window_tensor
    (generation hν hS ha hl hn hu hW ht he)
    (Lower.Duality.exterior_test hν hW (ht.mono_left hu) hf.exterior)
    (cyclic hν hS ha hl hn hu hW ht he hf)
    (Lower.Surface.speed hν hW (ht.mono_left hu))
    (spatial hν hW (ht.mono_left hu))
    (translation_vacuum hν hW (ht.mono_left hu))
    (translation_time hν hW (ht.mono_left hu))
    (zero_energy hν hW (ht.mono_left hu))
    hd hn' hE hb hi

theorem separable : TopologicalSpace.SeparableSpace H := by
  have hb : (Metric.ball (0 : ℂ) 1).Nonempty := Metric.nonempty_ball.mpr one_pos
  obtain ⟨e,h⟩ := tensor hν hS ha hl hn hu hW ht he hf (E := Metric.ball 0 2)
    Metric.isOpen_ball hb Metric.isOpen_ball Metric.isBounded_ball
    (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num)))
  exact separable_of_split (Light.Plane.origin_norm ..)
    (cyclic hν hS ha hl hn hu hW ht he hf _ Metric.isOpen_ball hb)
    e (fun X hX => h X hX 1 (one_mem _) Ω)

theorem irreducible : ∀ A ∈ (N univ).commutant, ∃ c : ℂ, A = c • (1 : H →L[ℂ] H) :=
  Lower.Surface.irreducible
    (generation hν hS ha hl hn hu hW ht he)
    (Lower.Duality.exterior_test hν hW (ht.mono_left hu) hf.exterior)
    (cyclic hν hS ha hl hn hu hW ht he hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Physical
end
