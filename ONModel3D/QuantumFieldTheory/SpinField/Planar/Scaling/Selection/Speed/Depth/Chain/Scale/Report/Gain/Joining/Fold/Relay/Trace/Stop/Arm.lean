module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Stop.Stored
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Stop.Quote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Prefix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Recover the scalar arm at every strictly earlier cut. The true volume multiplies both the prediction and its measured column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Stop

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor Word)
open Network.Eliminate (low)
open TreeJet (Kernel Model)
open Relay.Layout (Context Readout precision)
open Relay.Relative (Certificate)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Real (exp)
open PowerSeries (coeff)
open scoped Classical Topology

attribute [local instance] Panel.finite
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {A κ : Type} [Fintype A] [Nonempty A] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N j B n i L n₀ D : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)} {δ θ A₀ C b₀ ε σ α M H : ℝ}
    {F : Flow.Frame κ} {t : Fee κ} {hν : IsFreeBoundaryState betaChi t.ν}
    {h : Context K N j B n p R ρ F t.book ε r}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {f : ℕ → Readout A Direction m N j ρ} {g : ℕ → Readout A ℝ m N j ρ}

open Lag.Axis (scale)
open Fold.Lag.Band (Cut rung)
open Relay.Layout (level Placed)
open Trace.Range (Scope Available)

variable {u T K₀ d q : ℕ} {V : Word A (j^2) → Direction}
    {Y : Spacing → κ → ℕ → ℝ}

theorem arm (hQ : Quote t F m N K₀ j B σ α H M) (hσ : 0 < σ)
    (hs : Scope N K₀ T j) (hF : F.period = (width m:ℝ)) (hB : F.ratio.val = (B:ℝ))
    (hv : Stored t hν e K P Q F N B D n₀ R ρ ε θ A₀ C b₀ δ σ V Y)
    (hy : Marks F K₀ T j t.k α Y) (hcut : Cut F K₀ T u n)
    (h : Context K N j B n p R ρ F t.book ε (scale F (u+n*F.long) T)) :
    ∃ f : ℕ → Readout A Direction m N j ρ, ∃ g : ℕ → Readout A ℝ m N j ρ,
      Certificate t hν h P Q f g e D n₀ θ A₀ C b₀ δ ∧
      Output Q (h.plan.panel h.interior P n) t.k t.r (volume B (scale F (u+n*F.long) T).val n)
        (Relay.Record.signal h Q t.k σ V) (exp (H*j)) (exp (-(M+3)*j)) (exp (4*α*j)) := by
  let r := scale F (u+n*F.long) T
  have hn := hcut.length.trans hs.fits
  have hlow := hs.start.trans hcut.start.2
  have hhigh : (B:ℝ)^n*r.val ≤ (width m:ℝ)^j := by
    rw [← hB,← hF]
    exact (hcut.volume (Fin.last n)).2.trans (pow_le_pow_right₀ F.period_gt.le hs.fits)
  have hr : 1 ≤ r.val := (by norm_num : (1:ℝ) ≤ 128).trans h.plan.start.large_radius
  have hu : r.val ≤ (B:ℝ)*(j:ℝ)^K₀ := by
    rw [← hB]
    exact hcut.stop.le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hs.fits) _) F.ratio.property.le)
  obtain ⟨f,g,c,hc⟩ := hv h hlow hhigh
  refine ⟨f,g,c,Trace.stop c le_rfl hQ.scale hσ hQ.radius
    ((Nat.add_le_add_left hn _).trans hQ.length) hQ.first hQ.fee hQ.decay
    (hQ.expense n hn r.val hr hu) V ?_⟩
  intro i hi z o ho
  let q : Fin (n+1) := ⟨i,by omega⟩
  have hm := hy u n hcut q z o ho
  rw [← Lag.Band.level_eq] at hm
  have hc' := hc i hi z o ho
  have tri (a b : ℝ) : |a| ≤ |a-b|+|b| := by
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  exact (tri _ _).trans ((add_le_add hc' hm).trans hQ.absorb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Stop
end
