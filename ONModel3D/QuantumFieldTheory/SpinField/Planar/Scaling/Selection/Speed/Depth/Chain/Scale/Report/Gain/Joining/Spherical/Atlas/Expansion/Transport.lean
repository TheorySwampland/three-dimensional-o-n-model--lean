module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Expansion.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Integral.Transit

/-! Read a finite array of local sine sensors from its raw
unmarked magnetic graph moments, in the original individual charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

namespace Expansion

open MeasureTheory Finset Reference.Observation
open Stress.Shear.Net.Law (memLp_product memLp_power)
open scoped Classical
variable {J : Type} [Fintype J] {μ : FieldLaw 2}
  (f : J → SpinTest 2) (e : J → ℝ)

open QFTInfra.Foundation (Point)
open Critical (RealTest)
open Critical.Interaction (Kernel)

structure Input (Δ : ℝ) where
  D : Set (Point 2)
  site : Point 2 → Point 2
  scale : Point 2 → ℝ
  color : Fin 2
  test : RealTest
  physical : SpinTest 2
  leg : Integral.Leg Δ D site scale color test physical
  frequency : ℝ
  pos : 0 < frequency

variable {Δ : ℝ} {K : Kernel 2} (d : J → Input Δ)

def density (K : Kernel 2) (k : J → ℕ) (x : Integral.Config (count k)) :=
  K (count k) (fun i => (d (source k i)).color)
    (fun i => (d (source k i)).site (x i)) *
    ∏ i, (d (source k i)).scale (x i) ^ Δ * (d (source k i)).test (x i)

theorem moment (hm : RepresentsCompactMoments μ K) (k : J → ℕ) :
    Integrable (density d K k) volume ∧
      mixedMoment μ (fun i => (d (source k i)).physical) = ∫ x, density d K k x :=
  Integral.moment hm (fun i => (d (source k i)).leg)

theorem transport {A : Type} (L : (J → A) → ℝ) (v : J → A) (u : J → ℕ → A)
    (hμ : FirstZero.RegularLaw μ) (hm : RepresentsCompactMoments μ K)
    (hs : Sums (fun i => (d i).frequency) L v u)
    (hr : ∀ k : J → ℕ, L (fun i => u i (k i)) = ∫ x, density d K k x) :
    L v = ∫ ω, ∏ i, sine (d i).frequency (ω (d i).physical) ∂μ.toMeasure :=
  series (fun i => (d i).physical) _ L v u hμ (fun i => (d i).leg.compact)
    (fun i => (d i).pos) hs fun k => (hr k).trans (moment d hm k).2.symm

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
