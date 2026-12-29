module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Wick

/-! A sequence of reflected lattice probes. Its two inputs are joint
convergence off the collision set and one uniform two-point bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open StatisticalMechanics.PhaseDiagram
open Thermal.Infrared.Replica.Matching (charge)
open NonGaussian (twoPoint betaChi)
open NonGaussian.Dipole (corr)
open Thermal.Dose
namespace Lattice

variable {α M : ℝ} {ν : Thermal.Bond.State}

structure Mesh (ν : Thermal.Bond.State) (K : Kernel 2) (Δ α : ℝ) where
  active : Thermal.Length.Return.Active ν
  free : IsFreeBoundaryState betaChi ν
  dimension : 0 < Δ
  lower : 0 < α
  upper : α < 3/2
  sites : ℕ → Point 2 → Site
  measurable : ∀ i, Measurable (sites i)
  unit : ℕ → ℝ
  pos : ∀ i, 0 < unit i
  control : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ x y, x ≠ y →
    unit i * unit i * twoPoint ν (sites i x - sites i y) ≤ C * gap α x y
  limit : ∀ {n : ℕ} (z : Config 2 n), Function.Injective z → ∀ q : Fin n → Bool,
    Tendsto (fun i => (∏ j, mass Δ (z j) * unit i) *
      corr ν (charge q (sites i ∘ z))) atTop (𝓝 (reading K Δ q z))

def Probe.pull (ξ : Probe) (F : Point 2 → Point 2) (hn : ∀ x ≠ 0, F x ≠ 0)
    (hc : ∀ x ≠ 0, ContinuousAt F x) : Probe where
  site := ξ.site ∘ F
  measurable := ξ.measurable.comp (measurable_of_continuousOn_compl_singleton 0
    fun x hx => (hc x hx).continuousWithinAt)
  unit := ξ.unit ∘ F
  nonneg _ := ξ.nonneg _
  continuous x hx := (ξ.continuous _ (hn x hx)).comp (hc x hx)

namespace Mesh

variable (r : Mesh ν K Δ α)

def inside (i : ℕ) : Probe where
  site := r.sites i
  measurable := r.measurable i
  unit x := mass Δ x * r.unit i
  nonneg _ := mul_nonneg (mass_nonneg ..) (r.pos i).le
  continuous _ hx := (continuous_radius.continuousAt.rpow_const
    (Or.inl (radius_pos hx).ne')).mul continuousAt_const

def outside (i : ℕ) : Probe :=
  (r.inside i).pull inversion (fun _ hx => inv_ne hx) (fun _ hx => inv_continuousAt hx)

def word (i : ℕ) (q : Fin n → Bool) (z : Config 2 n) :=
  (∏ j, mass Δ (z j) * r.unit i) * corr ν (charge q (r.sites i ∘ z))

end Mesh

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
