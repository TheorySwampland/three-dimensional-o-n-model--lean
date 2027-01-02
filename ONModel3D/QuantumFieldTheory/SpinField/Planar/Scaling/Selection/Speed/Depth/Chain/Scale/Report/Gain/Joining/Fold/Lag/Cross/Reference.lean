module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Access
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The physical ruler on the parent sheet diverges even at the lowest live child radius. Only the child's polynomial cutoff is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

open Critical Filter Finset Reference Network PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open TreeJet (late table Baseline Consistent late_high late_stage)
open Relay
open Actual.Ancestor.Insert (pair)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Real (exp)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K N j m B i n s k : ℕ} {F : Flow.Frame κ} {b : Book κ} {Q : Channel (width m) A}
    {p : Site} {R ρ r : Spacing} {ε M : ℝ}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {T : ℕ → ℕ}
    {lab : Fin 2 → A → ℝ} {x y : X}
    {W : ∀ (_ : ℕ) (j : ℕ), X → X → Recovery.Letter.Word A (j^2) → Direction}
    {u : List Signal.Mark} {ζ : ℝ} {o d : ℕ}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem prior_distance (F : Flow.Frame κ) (hK : 1 ≤ K) (D : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ i, Band.Live F K j i → D ≤ Lag.Panel.distance F i (j-1) := by
  have ht : Tendsto (fun j : ℕ => F.ends.unit.val*(j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop F.ends.unit.property
  filter_upwards [ht.eventually_ge_atTop ((D:ℝ)*F.period),eventually_ge_atTop 1]
    with j hd hj i hi
  have hv := Band.earlier_scale F i (j-1)
  rw [Nat.sub_add_cancel hj] at hv
  have hh : (j:ℝ) ≤ F.period * (Axis.scale F i (j-1)).val :=
    (le_self_pow₀ (Nat.one_le_cast.mpr hj) (Nat.ne_of_gt hK)).trans (hi.2.trans_eq hv)
  rw [Base.distance_val]
  apply Nat.le_floor
  apply le_of_mul_le_mul_right _ F.period_pos
  rw [mul_assoc,mul_comm (Axis.scale F i (j-1)).val]
  exact hd.trans (mul_le_mul_of_nonneg_left hh F.ends.unit.property.le)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype κ]
    {q : ℕ × ℕ → Letters A}

theorem reference_price (hs : Base.Sample l T Q lab U q W k)
    (F : Flow.Frame κ) (ζ : ℝ) :
    ∃ D, ∀ᶠ z : ℕ × ℕ in late l T,
      ∀ x : X, ‖x‖ ≤ 1 → ∀ i, D ≤ Lag.Panel.distance F i z.2 →
      let G := exp (2*Real.log F.period*z.2)
      2 ≤ G ∧ |ζ| ≤ G ∧ (Axis.scale F i z.2).val ≤ G ∧
      testNorm k 1 (Relay.Positive.divisor lab U z.1 (-(z.2:ℤ)) x
        (Lag.Panel.distance F i z.2)) ≤ G^Base.power k := by
  obtain ⟨B,hB,hc⟩ := Base.covering F
  obtain ⟨D,Z,hZ,hf⟩ := hs.floor
  let ε := Real.log F.period
  have hε := Real.log_pos F.period_gt
  have hε' : 0 < 2*ε := mul_pos two_pos hε
  refine ⟨D,?_⟩
  filter_upwards [late_high.eventually hc,late_high.eventually (eventually_ge_atTop 2),
    late_high.eventually (Base.fare lab F k Z hε),
    late_high.eventually (Base.beyond hε' |ζ|),hf,Base.price hs.price B k hB hε']
    with z hz hj ht hζ hv hq x hx i hi
  let A₀ := exp (ε*z.2)
  let G := exp (2*ε*z.2)
  have hm : G = A₀*A₀ := by
    unfold G A₀
    rw [← Real.exp_add]
    congr 1
    ring
  obtain ⟨h₂,hR,_,_,ha,hU⟩ := ht
  have hM : A₀ ≤ G := by
    rw [hm]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (le_trans (by norm_num) h₂)
  have hr : (Axis.scale F i z.2).val ≤ A₀ := by
    unfold A₀ ε
    rw [mul_comm,Real.exp_natCast_mul,Real.exp_log F.period_pos]
    exact Band.below_top ..
  have hp := hs.baseline z.1 (-(z.2:ℤ))
  have hf' : Lag.Panel.RealLeg (q z) lab (Lag.Panel.distance F i z.2) G := by
    refine Base.real_leg hZ (hv _ hi) ?_
    rw [hm]
    exact mul_le_mul hU hr (Axis.scale F i z.2).property.le (Real.exp_pos _).le
  exact ⟨h₂.trans hM,hζ,hr.trans hM,
    Base.reciprocal_price hp (hs.actual z) (h₂.trans hM) (hR.trans hM)
      (fun c v => (ha c v).trans hM)
      (hq hp x hx _ (Lag.Panel.axis_inside (hz i).1) (Base.pair_card hj _)) hf'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
