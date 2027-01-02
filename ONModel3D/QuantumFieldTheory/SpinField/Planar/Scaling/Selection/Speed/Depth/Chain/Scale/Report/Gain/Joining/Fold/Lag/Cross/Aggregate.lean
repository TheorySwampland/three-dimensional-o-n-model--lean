module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Row
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reassemble the full parent row at the measured radius, with one common coefficient bound for the original signed weights. -/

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

theorem weighted {ι τ : Type} [Fintype ι] [Fintype τ]
    (A : ι → τ → ℝ) (v w : τ → ℝ) (hw : ∑ t, |w t| ≤ exp j)
    (ha : ∀ t, |(∑ c, A c t) - Fintype.card ι * v t| ≤ Fintype.card ι * exp (-2*j)) :
    |(∑ c, ∑ t, w t * A c t) - Fintype.card ι * ∑ t, w t * v t| ≤
      Fintype.card ι * exp (-1*j) := by
  rw [sum_comm,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (t) : |(∑ c, w t * A c t) - Fintype.card ι * (w t * v t)| ≤
      |w t| * (Fintype.card ι * exp (-2*j)) := by
    rw [← mul_sum,mul_left_comm (Fintype.card ι:ℝ),← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (ha t) (abs_nonneg _)
  refine (sum_le_sum (fun t _ => he t)).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  ring

variable [Fintype κ] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ × ℕ → Letters A}

theorem parent_row (hQ : Meet.Mixing.Interior Q)
    (hs : Base.Sample l T Q (Lag.Panel.scaled ζ lab) U q W k)
    (hcons : ∀ s n, Consistent U s n)
    (ht : ∀ P : ℕ, ∀ᶠ z : ℕ × ℕ in late l T,
      Compared hQ U W k (TreeJet.Layout.budget m N) z.1 z.2 (exp (-(P:ℝ)*z.2)))
    (ha : ∀ i a, |lab i a| ≤ 1) (hF : F.period = width m)
    (he : F.ends = b.ends) (hK : 1 ≤ K) :
    ∀ᶠ z : ℕ × ℕ in late l T,
      ParentRow Q F b (Lag.Panel.scaled ζ lab) U W
        (Base.measured F b (Lag.Panel.scaled ζ lab) U W) K N k z.1 z.2 := by
  obtain ⟨P,hP⟩ := budget hs he hK
  have hw : ∀ᶠ j : ℕ in atTop, weight b ≤ exp j :=
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hP,ht P,late_high.eventually hw,late_high.eventually_ge_atTop 1]
    with z hq hu hw₀ hj hU x hx y hy d hd B hB n i R ρ r ε H hi hp hr c o ho
  let a := Lag.Panel.scaled ζ lab
  let T₀ := table hU (Layout.domain m z.2) x
  let p := Axis.scale F d (z.2-1)
  let A₀ (u : ↥(box m)) (w : (b.outer c).support) :=
    coeff o (C (Relay.volume B r.val i) * T₀.law
      (Compare.coarse (H u) hi c w (hp u) a U z.1 x *
        Record.original (H u) T₀ (W z.1 z.2 x y)))
  let v₀ (w : (b.outer c).support) :=
    coeff o (C (p.val^3) * insertMarked a U z.1 (z.2-1) (Raw.code b.unit p w.val.val)
      (W z.1 (z.2-1)) x y)
  have hc (u : ↥(box m)) :
      Record.amount (H u) hi (hp u) T₀ a U z.1 x (W z.1 z.2 x y) c false o =
        ∑ w, Axis.weight b c w * A₀ u w :=
    lines b c T₀ (fun w => Compare.coarse (H u) hi c w (hp u) a U z.1 x)
      (Record.original (H u) T₀ (W z.1 z.2 x y)) _ o
  have hc' : Base.measured F b a U W z.1 x y (z.2-1) d c o =
      ∑ w, Axis.weight b c w * v₀ w := by
    rw [Base.measured,Axis.field,Axis.observable,Axis.rear,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [code]
    unfold v₀
    rw [coeff_C_mul,mul_left_comm]
  change |(∑ u : ↥(box m), Record.amount (H u) hi (hp u) T₀ a U z.1 x
    (W z.1 z.2 x y) c false o) - Fintype.card (↥(box m)) *
    Base.measured F b a U W z.1 x y (z.2-1) d c o| ≤ _
  simp_rw [hc,hc']
  exact weighted A₀ v₀ (Axis.weight b c) ((weight_le b c).trans hw₀)
    (fun w => parent_entry hQ hs.baseline hcons hu hq ha hj hx hy hd hB H hi hp hr hF c w ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
