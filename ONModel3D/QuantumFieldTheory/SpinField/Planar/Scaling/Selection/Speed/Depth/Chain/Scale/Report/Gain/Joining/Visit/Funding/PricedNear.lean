module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Specified
import Mathlib.Tactic.Linarith

/-! Near the stationary origin, every measured token has the prescribed sheet and inverse prices. The neighborhood is chosen in the full parameter space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

universe uΞ

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open scoped Classical Topology

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Critical.Interaction (OrthogonalLaw Kernel)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Print (scaled)
open Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Equator.Rigid (normalizedLaw normalizedKernel)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Precision.Seed.Bare.Rooted (ChartPrint FieldChart FieldPrint)
open QFTInfra.Foundation Stress

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {v₀ : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v₀ r}
    {a : StationaryCoordinates v₀.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v₀.estimates s.dynamics.Q) v₀.q s.dynamics.F}
    {α : ℝ} {W : Fields a α} {σ : ℝ} {k : ℕ}
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W o₀ η₀)
    {τ : Type} {g : τ → (Fin r → ℝ) → ℝ}


open scoped Ring
local notation "C₁" => (2 + max 1 ‖t.gain.sheet‖)
local notation "A₁" => (1 + ‖(LinearMap.toContinuousLinearMap
  (Mark.gram t.frame (Grade.law (normalizedKernel Q) Δ)))⁻¹ʳ‖)

theorem priced_near (hμ : μ.val ≤ 1/10) {x : (Fin r → ℝ) → Table.Map t.frame.Tone}
    (hx : x 0 = t.frame.slice t.gain.sheet μ.width) (ha : AnalyticAt ℝ x 0)
    (hc : J.move (x 0) = (X.atWidth μ hμ).base) :
    ∀ᶠ w in 𝓝 (0 : Fin r → ℝ),
      Nonempty (Token t (X.atWidth μ hμ) (J.move (x w)) (x w) (V.kernel w) (V.exponent w)) →
      ∃ p₁ : Grade.Raw t.gain t.book μ C₁ A₁ Δ,
        p₁.K = V.kernel w ∧ p₁.δ = V.exponent w := by
  let S := X.atWidth μ hμ
  have hx₀ := ha.continuousAt.tendsto
  have hd := (J.move.continuous.tendsto (x 0)).comp hx₀
  rw [hc] at hd
  rw [hx] at hx₀
  have ht := ((Slot.put_analytic t.gain.sheet μ _).continuousAt.tendsto.comp hx₀).norm
  rw [t.frame.put_slice] at ht
  have hv := V.analytic_height.continuousAt.tendsto
  rw [V.at_zero] at hv
  filter_upwards [ht.eventually_lt_const (lt_add_one _),hd.eventually (inverse_bound S),
    hd.eventually S.realizes,hv.eventually_const_le (sub_lt_self Δ zero_lt_one),
    hv.eventually_le_const (lt_add_one Δ)] with w hw hD hR h₁ h₂
  rintro ⟨e₀⟩
  have he : e₀.stamp.D = (inverse S (J.move (x w))).toLinearMap :=
    LinearMap.ext fun y => ((hR e₀.stamp).dual y).symm
  refine ⟨⟨V.kernel w,V.exponent w,e₀.exchangeable,e₀.conformal,e₀.continuous,
    ⟨h₁,h₂⟩,e₀.stamp.D,e₀.dual,?_,x w,e₀.printed,?_⟩,rfl,rfl⟩
  · intro i j
    rw [he]
    have hb := hD i j
    unfold S at hb
    rw [zero_inverse t J hμ] at hb
    exact hb.trans_eq (add_comm _ _)
  have h₁' := le_max_left (1:ℝ) ‖t.gain.sheet‖
  have h₂' := le_max_right (1:ℝ) ‖t.gain.sheet‖
  change ‖t.frame.put t.gain.sheet μ.width (x w)‖ < ‖t.gain.sheet‖+1 at hw
  exact max_le (by linarith only [h₁']) (by linarith only [hw,h₂'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
