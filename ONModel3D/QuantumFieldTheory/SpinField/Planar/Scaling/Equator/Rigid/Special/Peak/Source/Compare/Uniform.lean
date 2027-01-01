module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Compare.Visit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sensor comparison is uniform in the chord threshold.
For the converse change the sensor may be held fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Compare

open Real Filter Set Metric
open Critical NonGaussian Stress.Fixed
open Final (Scene Rates series)
open Peak Peak.Curvature
open scoped Topology

open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (probe Window)
open Sampled (Visit)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {O V : Set (FieldLaw 2)} {r : Rates} {K : ℝ}

variable {ho : IsOpen V} {hv : s.F ⊆ V} {z : ℕ → Sample} {u : Ultrafilter ℕ}
    {E : (s.narrow V ho hv).Correction} {y : ℕ → ℝ × ℝ}

def Uniform (s : Scene hν hS hp)
    (P : Set (FieldLaw 2) → Rates → ℝ → Prop) : Prop :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
    ∀ r : Rates, s.Room r δ C₀ → ∀ K ≥ (1:ℝ), P O r K

def CompactSensor (s : Scene hν hS hp) (O : Set (FieldLaw 2)) (r : Rates) (K : ℝ) :=
  ∀ᶠ n in (atTop : Filter ℝ), ∀ η > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ),
    Deep s O r K (fun F w _ a t σ => ∀ ε > (0:ℝ), ∀ b ∈ Ioc (0:ℝ) h,
      |probe F w t σ ε n b - probe F w t σ ε n h| ≤ η*a^2)

def CompactGate (s : Scene hν hS hp) (O : Set (FieldLaw 2)) (r : Rates) (K : ℝ) :=
  ∀ᶠ n in (atTop : Filter ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ η > (0:ℝ),
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Deep s O r K (fun F w _ a t σ => ∀ b ∈ Ioc (0:ℝ) ε,
      |probe F w t σ b n h - probe F w t σ ε n h| ≤ η*a^2)

def Wide (s : Scene hν hS hp) (O : Set (FieldLaw 2)) (r : Rates) (K : ℝ) :=
  ∀ η > (0:ℝ), ∀ᶠ n in (atTop : Filter ℝ),
    Deep s O r K (fun F w M a t σ => ∀ ε > (0:ℝ),
      |probe F w t σ ε (r.b_x*M) (exp (-(r.b_h*M))) -
        probe F w t σ ε n (exp (-(r.b_h*M)))| ≤ η*a^2)

theorem wide (h : Final.Raw.Annulus s) : Uniform s (Wide s) := h

theorem shrinking {c : ℝ} (hc : 0 < c) (v : Visit (s.narrow V ho hv) E z u) :
    Tendsto (fun i => exp (-(c*stage s z i))) u (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((time v).const_mul_atTop hc))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Compare
end
