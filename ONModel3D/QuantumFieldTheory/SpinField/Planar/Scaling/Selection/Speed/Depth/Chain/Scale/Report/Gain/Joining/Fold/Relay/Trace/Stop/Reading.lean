module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Stop.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Finish.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Finish.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Stop at any requested placed radius and return the original clipped scalar. A measured arm is used as soon as the requested radius lies above its entrance scale. -/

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

open TreeJet (Transferable StableLaw)

theorem reading (hc : Meet.Mixing.Interior K)
    (hQ : Quote t F m N K₀ j B σ α H M) (hσ : 0 < σ)
    (hs : Scope N K₀ T j) (hF : F.period = (width m:ℝ)) (hB : F.ratio.val = (B:ℝ))
    (ha : Available K N j B R ρ F t.book ε)
    (hv : Stored t hν e K P Q F N B D n₀ R ρ ε θ A₀ C b₀ δ σ V Y)
    (hy : Marks F K₀ T j t.k α Y)
    (hD : TreeJet.Layout.budget m N ≤ D)
    (ht : Transferable K D j t.k t.r t.u.δ t.η Q)
    (hh : StableLaw K D j t.k t.r (precision t.u) t.η Q)
    (a : Placed m N j d p) (hl : 8*j^2 ≤ d) (hd : d ≤ width m * width m^T)
    (hp : StatisticalMechanics.move p (box (j^2)) ⊆ Layout.domain m j) :
    Reading hc Q P N t.k d p (exp ((H+2)*j)) (exp (-M*j)) (exp (6*α*j))
      (Relay.center Q ((Truncate.cut t.k (exp (σ*j)) ∘ V) ∘ crop hp)) := by
  have hm : (d:ℝ) ≤ F.period*F.period^T := by rw [hF]; exact_mod_cast hd
  rcases Range.select K₀ hs.positive hm with hd' | ⟨u,n,hcut,h₁,h₂⟩
  · have hb : (d:ℝ) ≤ 6*F.period*(j:ℝ)^K₀ := hd'.trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hs.fits) _)
        (mul_nonneg (by norm_num) F.period_pos.le))
    rw [hQ.radius] at ht hh
    exact Finish.local_read a hl hD ht hh t.u.tuning.room.1.le t.u.tuning.room.2
      (Layout.precision_pos _).le (Relative.Certificate.small t) t.small hQ.low hσ
      hQ.guard hb V hp
  have h := Range.build hs hF ha hcut ((add_le_add le_rfl h₁).trans a.bound)
  obtain ⟨f,g,c,hx⟩ := arm hQ hσ hs hF hB hv hy hcut h
  have hd' : 6*(Layout.level F.ratio (scale F (u+n*F.long) T) n).val ≤ d := by
    rwa [Lag.Axis.spread]
  exact Finish.transfer c le_rfl a hd' (pow_nonneg (mul_nonneg (by norm_num)
    F.period_pos.le) _) (Range.volume hB h₂) hQ.radius hσ hQ.guard (hQ.tight d a.limit) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Stop
end
