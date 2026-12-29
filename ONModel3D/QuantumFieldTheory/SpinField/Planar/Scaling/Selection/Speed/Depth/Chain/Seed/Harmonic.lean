module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Alternative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Harmonic.Tune
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A single finite trigonometric entrance is enough for every
odd grid and every detector. Its choice is made before choosing the
lookback depth, auxiliary windows, and block width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory NonGaussian Stress
open Recovery.Layer.Match Recovery.Letter
open Meet.Restart
open UniqueCFT.Report (Law)
open Asymptotics Reference
open Thermal.Exclusion.Wall.Prediction (pin)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ : ℝ} {p : RealTest} {μ : FieldLaw 2}

@[expose] noncomputable def trial {I : Type} [Fintype I]
    (Q : Tag.Vector I → Law A) (u : ℕ) (s : ℝ) :=
  Harmonic.rule Q u s

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem trial_continuous {I : Type} [Fintype I] (Q : Tag.Vector I → Law A) (u : ℕ) (s : ℝ) :
    ∀ a, Continuous (fun x => (trial Q u s x).mass a) :=
  Harmonic.continuous Q u s

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem trial_analytic {I : Type} [Fintype I] (Q : Tag.Vector I → Law A) (u : ℕ) (s : ℝ) :
    ∀ a x, AnalyticAt ℝ (fun y => (trial Q u s y).mass a) x :=
  Harmonic.analytic Q u s

theorem harmonic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (h : Tag.Fits ν ε f R e d)
    (hψ : Stair.Interior ψ) (freq : ℝ) (hδ : 0 < δ) :
    ∃ (c : Spacing) (u : ℕ) (s : ℝ), 0 < u ∧ 0 < s ∧
    ∀ {J : Type} [Fintype J] {g : J → RealTest} {m : ℕ} {z t τ : ℝ},
      Rule hν hS h hψ freq δ τ g m z t → τ ≤ δ/2 →
      ∀ {b : Spacing}, (joint hν S p μ b).NeBot → 0 < m →
      (∀ᶠ L in joint hν S p μ b, Tag.Ready ν (1/2) 2 g m z t L) →
      ∀ L : ℕ, ∀ {w D : ℕ → ℝ}, Meet.PositiveScale (axis ν S p μ m L) w →
      Common (axis ν S p μ m L) w D → ∀ j N (v : Word (A × Tag.Bits) N) (i : ℕ),
      let K := Tagged.Omit.channel ψ f R e freq g m z t
      let U := Meet.Restart.Vector.reader (Tag.tests ψ f) (Tag.channel e (trial R u s) freq)
        (Tag.channel_continuous e _ freq (trial_continuous R u s))
      let Y := initial ν S (scale ν S p c) U m L
      (fun n => entries (letters hν S h ψ freq g m z t L (n+j)) (box N) v -
        entries (fresh K Y (Meet.Weight.actual w D n) (n+j)) (box N) v)
          =O[axis ν S p μ m L] fun n => w n^i := by
  obtain ⟨H,hH,hpin⟩ := pin Current.bounded_twist
  let r₀ := δ/2 / Real.sqrt H
  have hr : 0 < r₀ := by unfold r₀; positivity
  have hδ' : Real.sqrt H * r₀ ≤ δ/2 := by
    rw [mul_comm,show r₀ * Real.sqrt H = δ/2 from div_mul_cancel₀ _ (Real.sqrt_pos.mpr hH).ne']
  obtain ⟨c,hc⟩ := limit_ratio hν hS hp hμ
  obtain ⟨u,s,hu,hs,hinit⟩ := tune hν ψ f e R freq h.continuous h.stable hr
  refine ⟨c,u,s,hu,hs,?_⟩
  intro J _ g m z t τ hK hτ b hb hm hready L w D hw hD j N v i K U Y
  have ht := on_axis hν hS hp hμ hb hm L
  have hrdy : ∀ᶠ n in axis ν S p μ m L, accepted ν g m z t L n := ht.eventually hready
  refine alternative hK hH hpin hr.le hδ' hτ hw hD hrdy
    (b := scale ν S p c) (U := U) ?_ j N v i
  have hh := hc.comp (ht.mono_right (show joint hν S p μ b ≤ approach ν S p μ from inf_le_left))
  filter_upwards [hh.eventually hinit] with n hn
  let W := trial R u s
  let T := Tag.channel e W freq
  have hT := Tag.channel_continuous e W freq (trial_continuous R u s)
  let M := radius m L n
  let a := ratio hν S p c M
  refine ⟨scaled ν (Tag.tests ψ f) T hT a M,
    scaled_aligned f W (trial_continuous R u s) ψ e freq a M,
    scaled_repeated (Tag.tests ψ f) T hT a M,hn M,?_⟩
  intro B x
  rw [initial,physical]
  exact scaled_mass _ _ hT (Tag.tests_zero hψ h.zero) hν hS p c M B x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
