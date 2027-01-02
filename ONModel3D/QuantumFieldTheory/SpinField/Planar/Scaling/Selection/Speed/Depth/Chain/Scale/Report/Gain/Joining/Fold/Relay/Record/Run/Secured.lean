module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Run.Dispatch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Centers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Rung
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Source.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Physical.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Physical.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Outcome
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Obtain every calibrated trial from the actual field measurements on the same late window and with fixed decay rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record.Run

open Critical Filter NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline late table)
open Relay.Clock (Fund Budget)
open Relay.Epoch.Physical (Sample)
open Relay.Layout (Context)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Real (exp)
open scoped Classical Topology

set_option maxRecDepth 6144
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {ψ : RealTest} {g : Tag.Gain} {ξ τ₀ ζ α C₁ A₀ C b₀ w : ℝ}
    {m B L L₀ n₀ n j i k N D t₀ : ℕ} {l : Filter ℕ} {T : ℕ → ℕ} {Λ : FieldLaw 2}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)}

variable {V : ℕ → ∀ j : ℕ, X → X → Word (A × Tag.Bits) (j^2) → Direction}
    {Y : ℕ → X → X → Lag.Band.Field κ}
    {F : Flow.Frame κ} {ε : ℝ}

local notation "lab" => fun i (u : A × Tag.Bits) => ζ * Tag.mark i u

theorem secured (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ g ξ τ₀)
    (hζ : 0 < ζ) (hm : 1 < width m) (hc : Meet.Mixing.Interior K) (ha : Growth ν α C₁)
    (hu : Exchange.Inputs l T K γ q U) (hmark : Expense.Marked γ lab)
    (b : Book κ) [FiniteDimensional ℝ (low Λ b.base w)]
    (e : OrthonormalBasis κ ℝ (low Λ b.base w)) (R : Spacing)
    (hA : 0 ≤ A₀) (hC : 0 ≤ C) (hB : 1 < B) (hb : 3 < b₀) (k : ℕ) (ρ : Spacing)
    (hs : ∀ n₀ L₀ : ℕ, ∀ᶠ z : ℕ × ℕ in late l T,
      ∃ L, ∃ P : Sensor (A × Tag.Bits) 0 L, ∃ W : Sensor (A × Tag.Bits) 0 (combine m L),
        Sample (U := U) hν b e R B A₀ C b₀ n₀ L₀ ψ g ξ τ₀ hc γ q
          (TreeJet.Transfer.ring hν).choose (TreeJet.Thick.aperture hν).choose hu.baseline z P W)
    (hgeom : ∀ N ≥ 1, TreeJet.Adjust.Geometry F b m t₀ N B R ρ ε)
    (hR : R.val ≤ 1/4096) (hρ : 64*ρ.val ≤ ε)
    (hV : ∀ n ≥ 2, ∀ δ > (0:ℝ), ∀ᶠ z : ℕ × ℕ in late l T,
      ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
        Potential.Posterior.Envelope (q z.1 (-(z.2:ℤ))) k (2*n) (exp (δ*z.2)) (V z.1 z.2 x y))
    (hy : Lag.Cross.Paired l T K F b lab U V Y) :
    Lag.Band.Secured l T Y F k := by
  classical
  obtain ⟨D₀,_,a,Z,hZ,G,hG,β,hβ,τ,hτ,H,hH,L₀,_,hz₀,_,N,hN,n₀,hw⟩ :=
    Source.window hν hf hζ hm hc ha hu hmark b e R hA hC hB hb k ρ hs
  let d := 4*N+8
  let D := TreeJet.Layout.budget m N
  have hb' : 1 < (B:ℝ) := Nat.one_lt_cast.mpr hB
  refine ⟨(B:ℝ)^3*a.a.r,Near.exponent B (Clock.base a.u 2),min τ 1,
    mul_pos (pow_pos (zero_lt_one.trans hb') _) a.a.pos,a.decay,
    Near.nonnegative hb'.le (Clock.base_one ..),lt_min hτ zero_lt_one,?_⟩
  intro ψ₀ δ hψ hδ
  let σ := min 1 (min ψ₀ δ / 8)
  have hσ : 0 < σ := by unfold σ; positivity
  have hm₀ : σ < 2 := (min_le_left ..).trans_lt (by norm_num)
  have hs₁ : 4*σ < ψ₀ := by
    linarith only [hψ, min_le_left ψ₀ δ, (show σ ≤ min ψ₀ δ / 8 from min_le_right ..)]
  have hs₂ : 4*σ < δ := by
    linarith only [hδ, min_le_right ψ₀ δ, (show σ ≤ min ψ₀ δ / 8 from min_le_right ..)]
  obtain ⟨t⟩ := Clock.prepare a.u k 2 2 σ
  have hd : 1 ≤ d := by unfold d; omega
  have hw₀ := hw D le_rfl 2 σ hσ t (request a m σ H)
  have hh := hgeom N hN
  have hc₀ := centers hh hc hR hρ
  have hs₀ := scheduled (a := a) t m d G Z (zero_le_one.trans hH) hσ hβ hd hs₁ hm₀ hs₂
  have hret := Epoch.Physical.returns hu (le_refl D) k hσ (1+a.u.l*H) V hV
  refine ⟨d,hd,?_⟩
  filter_upwards [hw₀,TreeJet.late_high.eventually hs₀,TreeJet.late_high.eventually hc₀,
    hret,hy k d N hd hN] with z hz ht hw' hx hy' x bx y by' i _ n hcut
  obtain ⟨L,P,W,hp,hres,hj⟩ := hz
  obtain ⟨he,hm'⟩ := hj x bx
  let r := Lag.Axis.scale F (i+n*F.long) z.2
  obtain ⟨hr,hr',hn,hv,hi⟩ := step_bounds hh.width_eq hh.ratio hcut
  have hc' := hw' n r hr hv
  have hs' := hy' (hu.baseline _ _) x bx y by' i n hcut hh.ratio hc' child_bound
  have : Nonempty ↥(box m) := ⟨⟨0,mem_box_norm.mpr (by simp)⟩⟩
  refine trial (Ω := (↥(Layout.domain m z.2) → A × Tag.Bits))
    (B := (B:ℝ)) (R := r.val) hs' (fun u => ?_) (ht.band n)
  exact dispatch (U := U) (a := a) (t := t) (x := x) hp ht hres (le_refl D)
    (hc' u) (child_bound u) hC hZ hz₀ (zero_le_one.trans hG) hβ hB hσ (zero_le_one.trans hH)
    he (hm' (hc' u) (child_bound u) hr hv) hr hr' hn hcut.length hi (V z.1 z.2 x y)
    (hx hp.homogeneous x bx y by')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record.Run
end
