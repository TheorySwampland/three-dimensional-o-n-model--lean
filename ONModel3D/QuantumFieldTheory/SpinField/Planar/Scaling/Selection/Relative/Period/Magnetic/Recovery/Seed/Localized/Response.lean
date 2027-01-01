module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Beam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Replacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Center
import Mathlib.Tactic.Linarith

/-! Use the restored spectral contour from the actual high table. The same analytic family supplies the magnetic scalar and the two normalized exterior jets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Placement (Layout)
open Slot (scale scale_val scale_le_one scale_lattice Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local (multiply)
variable {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ}
    {k n j l : ℕ} {x : Fin k → Point 2} {η : Wide}

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (Supply)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply (Gap)
open Network.Eliminate (low)
open MvPowerSeries
open Slot (point)
open Magnetic.Germ (formal specialize)

variable {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {Q : FieldLaw 2} {Δ p d σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (X : Supply κ Q Δ p d q η)
    {M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (y : (ι → ℝ) → Table.Map X.F.Tone)
    (sp : Flow.Spectrum Q Δ) (hg : Gap σ Q Δ d)
    (k₀ : ℕ) (U : Values n (A → Mass X.F q)) (g : Fin 2 → A → ℝ)

local notation "Λ" => exteriorRead hn ψ X.h.fit.one X.h.upper η X.o y
local notation "B₀" => X.replacement hg sp k₀

def colorJet {F : Network.Flow.Frame κ} (Y : Values n (A → Mass F q)) (f : Fin 2 → A → ℝ) :
    Values n (Fin 2 → Mass F q) := fun i c => markedSlot Y f c i

def compensated (hz : ∀ i, constantCoeff (Z i) = 0)
    (hy : AnalyticAt ℝ y 0) (hy₀ : y 0 = X.base)
    (hu : ∀ i, Mark.Orbit.project (colorJet U g i) = colorJet U g i)
    (hs : Full.Substitute hn ψ B₀ y X.h Λ) :
    Beam X.h Λ U g where
  placement := X.c
  factor := specialize ψ (formal (Slot.factor X.o η ∘ y))
  amplitude := amplitude hn ψ B₀ y (colorJet U g)
  center := specialize ψ (formal (Mark.centerWeight X.o η y))
  tail i m := apply (expand hn ψ (Full.compress B₀ i m ∘ y)) (colorJet U g)
  replace i m O ho := hs O ho _ hu i m
  limit i := by
    have hγ : X.F.ratio.val^Δ < X.m.a*X.discount σ := by
      rw [X.restore]
      exact Real.rpow_lt_rpow_of_exponent_lt X.large (by linarith only [hg.positive])
    have he := amplified_limit hn ψ B₀ hz hy hy₀ hγ (X.loop_analytic hg sp)
      (fun _ _ => rfl) (colorJet U g) i
    have hc := Mark.center_analytic X.gauge hy hy₀
    have ht : expand hn ψ ((B₀).leg i ∘ y) =
        Power.pure (specialize ψ (formal (Mark.centerWeight X.o η y)))
          (point η (X.h.centerLeg X.c i)) := by
      change expand hn ψ (fun z => Mark.centerWeight X.o η y z • point η (X.h.centerLeg X.c i)) = _
      rw [weight_action hn ψ hc analyticAt_const,expand_const,shift_pure,mul_one]
    rw [ht,shift_pure] at he
    exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
