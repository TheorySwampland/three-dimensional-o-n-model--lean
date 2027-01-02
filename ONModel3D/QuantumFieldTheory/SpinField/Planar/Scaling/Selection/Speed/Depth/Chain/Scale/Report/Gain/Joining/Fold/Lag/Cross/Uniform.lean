module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Translate.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Broad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Translation
import Mathlib.Tactic.Positivity

/-! Translate all the physical fine tests in the late filter. The truncation order is chosen after the common volume and raw test costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

open Critical Filter Finset Reference Network PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open TreeJet (late table Baseline Consistent late_high late_stage)
open Relay
open Real (exp)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K N j m B i n s k : ℕ} {F : Flow.Frame κ} {b : Book κ} {Q : Channel (width m) A}
    {p : Site} {R ρ r : Spacing} {ε M : ℝ}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {T : ℕ → ℕ}
    {lab : Fin 2 → A → ℝ} {x y : X}
    {W : ∀ (_ : ℕ) (j : ℕ), X → X → Recovery.Letter.Word A (j^2) → Direction}
    {Y : ℕ → X → X → Band.Field κ}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable [Nonempty A] [Fintype κ] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ × ℕ → Letters A}

theorem fine_row (hs : Base.Sample l T Q lab U q W k) (he : F.ends = b.ends)
    (hc : ∀ s i, Consistent U s i) (ht : Exchange.Shifted l T U)
    (hv : ∀ d ≥ 2, ∀ᶠ z : ℕ × ℕ in late l T,
      ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
        Potential.Posterior.Envelope (q z) k (2*d) (exp (1/2*z.2)) (W z.1 z.2 x y))
    (hK : 1 ≤ K) (N : ℕ) :
    ∀ᶠ z : ℕ × ℕ in late l T,
      FineRow Q F b lab U W (Base.measured F b lab U W) K N k z.1 z.2 := by
  let D := TreeJet.Layout.budget m N + 1
  have hD : TreeJet.Layout.budget m N ≤ D := Nat.le_succ _
  obtain ⟨G,hG,hg⟩ := Epoch.broad hs.price hD k
  obtain ⟨H,hh⟩ := allowed hs he hK
  let M := 3*Real.log F.period+1
  obtain ⟨d,hd,h⟩ := Translate.translated (U := U) k G H M hG.le
  have hd' : (0:ℝ) < D := Nat.cast_pos.mpr (Nat.succ_pos _)
  filter_upwards [hg,hh,hv d hd,late_high.eventually h,ht k D (3+G+H+M),
    late_high.eventually (Base.beyond hd' (width m))]
    with z hg₀ hh₀ hv₀ h₀ ht₀ hw hU x hx y hy a ha B hB n i R ρ r ε h₁ p h₂ hi hp hr c o ho
  have hh' (S : Finset Site) (v : ↥S → A) : 0 < entries (q z) S v :=
    (hU.1 S v).trans_eq (hs.actual z S v)
  have hm : Exchange.Lift.Move U z.1 (-(z.2:ℤ)) x (Layout.domain m z.2) k
      (exp (D*(z.2:ℝ))) (exp (-(3+G+H+M)*z.2)) :=
    ht₀ x hx _ (Layout.domain_bound hD)
  have hshift := h₀
    (Compare.raw b c (fun w => Compare.fine h₁ hi c w lab U z.1 x))
    (Compare.raw b c (fun w => Compare.fine h₂ hi c w lab U z.1 x))
    hU (hc _ _) hm (hp.trans hw) (Raw.shift h₁ h₂ hi c lab U z.1 x)
    (hh₀ x hx a ha h₁ hi hr c) (hh₀ x hx a ha h₂ hi hr c)
    (W z.1 z.2 x y) (Relative.Certificate.accessible h₁) (Relative.Certificate.accessible h₂)
    hh' (hs.hom z) (Base.base hU (hs.actual z) _ x) (hg₀ hU x hx) (hv₀ x hx y hy)
  exact shift (h₀ := h₁) (h := h₂) hi (by rw [norm_zero]; exact Nat.cast_nonneg _) hp
    hU (hc _ _) hB hr W c ho hshift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
