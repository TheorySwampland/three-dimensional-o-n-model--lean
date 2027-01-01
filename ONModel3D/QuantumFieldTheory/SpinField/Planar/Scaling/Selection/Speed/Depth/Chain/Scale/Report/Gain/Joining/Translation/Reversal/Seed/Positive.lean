module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Trial

/-! The unmarked empty term is real and nonzero on a germ for the fixed trial. No lower bound uniform in the volume is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)

variable {κ : Type} {F : Frame κ} {η θ a b : Wide} {B : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (G : Route.Body I Z F u r Z₀.zone η θ B K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t L δ δ₀ c₀ : ℝ} {U : Finset Site}
    (ha : η.val < a.val) (hab : a.val < b.val) (hb : b.val < θ.val)

variable {Ω J V : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype V] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → J → Law V}
    {q : Law (J → V)} {g : (J → V) → ℝ}

variable {Z₀ b₀ z P R ha hab hb}

omit [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I] [Fintype Z] in
theorem uncharged_real (t : ℝ) :
    (uncharged (b := b) Z₀ z R t).im = 0 := Complex.ofReal_im _

omit [Fintype A] [Nonempty A] in
theorem uncharged_positive (Z₀ : Tilt A) (z : Z) (I : Type) [Fintype I] [DecidableEq I]
    (F : Frame κ) (u r B K : ℝ) (ha : η.val < a.val) (hab : a.val < b.val)
    (hb : b.val < θ.val) (hq : Base μ Q q δ₀) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ (G : Route.Body I Z F u r Z₀.zone η θ B K)
      (R : Reading (Label.State I Z F u r Z₀.zone)) (c : ℝ),
      (G.record.tighten ha (hab.trans hb)).Decoupled R c μ Q (fun _ => 1) →
      1/2 < (uncharged (b := b) Z₀ z R t).re ∧ uncharged (b := b) Z₀ z R t ≠ 0 := by
  filter_upwards [vacuum_positive F (Label.State I Z F u r Z₀.zone) a b (B+K) Z₀.zone hq]
    with t ht G R c h
  have hp := ht _ R (Route.Body.initial I z F u r Z₀.zone) c (h.front hab hb.le)
    (G.vacant z).1 (G.vacant z).2
  exact ⟨hp,Complex.ofReal_ne_zero.mpr ((by norm_num : (0:ℝ) < 1/2).trans hp).ne'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
