module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Read
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Price all copies of the parent reciprocal and the parent volume together, before fixing the precision of the common unnormalized comparison. -/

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

variable [Fintype κ]

def cost (b : Book κ) (k : ℕ) := 3 + Base.markPower k (length b)

theorem amount (he : F.ends = b.ends) (hm : 2 ≤ M) (hζ : |ζ| ≤ M)
    (hr : (Axis.scale F i j).val ≤ M)
    (h : testNorm k 1 (Relay.Positive.divisor (Lag.Panel.scaled ζ lab) U s (-(j:ℤ)) x
      (Lag.Panel.distance F i j)) ≤ M^Base.power k) (z : κ) (w : (b.outer z).support) :
    |(Axis.scale F i j).val^3| *
      testNorm k 1 (factor ζ lab U s j (Raw.code b.unit (Axis.scale F i j) w.val.val) x)
      ≤ M^cost b k := by
  have hM : 1 ≤ M := le_trans (by norm_num) hm
  have hp := zero_le_one.trans hM
  have hl := length_le b z w
  have hu : (Raw.code b.unit (Axis.scale F i j) w.val.val).length = w.val.val.length :=
    List.length_ofFn
  rw [factor,hu,Raw.normalize,height he,test_scale,abs_pow ζ,cost,pow_add,
    Base.markPower,pow_add,pow_mul,abs_of_pos (pow_pos (Axis.scale F i j).property 3)]
  refine mul_le_mul (pow_le_pow_left₀ (Axis.scale F i j).property.le hr 3) ?_
    (mul_nonneg (pow_nonneg (abs_nonneg _) _) (apply_nonneg ..)) (pow_nonneg hp _)
  refine mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) hζ _).trans
    (pow_le_pow_right₀ hM hl)) ?_ (apply_nonneg ..) (pow_nonneg hp _)
  refine le_trans ?_ (pow_le_pow_right₀ (one_le_pow₀ hM) hl)
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    WordJet.prod_le (test_one k 1).le univ
      (fun _ : Fin w.val.val.length => Relay.Positive.divisor (Lag.Panel.scaled ζ lab)
        U s (-(j:ℤ)) x (Lag.Panel.distance F i j)) (B := fun _ => M^Base.power k)
      (fun _ _ => h)

def Budget (F : Flow.Frame κ) (b : Book κ) (ζ : ℝ) (lab : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X) (K k P s j : ℕ) : Prop :=
  ∀ x : X, ‖x‖ ≤ 1 → ∀ i, Band.Live F K j i →
  ∀ (z : κ) (w : (b.outer z).support),
    let r := Axis.scale F i (j-1)
    |r.val^3| * testNorm k 1 (factor ζ lab U s (j-1) (Raw.code b.unit r w.val.val) x) *
      exp (-(P:ℝ)*j) ≤ exp (-2*j)

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : ℕ × ℕ → Letters A}

theorem budget (hs : Base.Sample l T Q (Lag.Panel.scaled ζ lab) U q W k)
    (he : F.ends = b.ends) (hK : 1 ≤ K) :
    ∃ P : ℕ, ∀ᶠ z : ℕ × ℕ in late l T, Budget F b ζ lab U K k P z.1 z.2 := by
  obtain ⟨D,hd⟩ := reference_price hs F ζ
  obtain ⟨P,hP⟩ := exists_nat_ge (2+(cost b k:ℝ)*(2*Real.log F.period))
  refine ⟨P,?_⟩
  filter_upwards [Relay.Positive.earlier.eventually hd,late_high.eventually (prior_distance F hK D)]
    with z hz h₀ x hx i hi c w
  obtain ⟨hm,hζ,hr,h⟩ := hz x hx i (h₀ i hi)
  refine (mul_le_mul_of_nonneg_right (amount he hm hζ hr h c w) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  have hpos := Real.log_pos F.period_gt
  have hle : (((z.2-1:ℕ)):ℝ) ≤ z.2 := Nat.cast_le.mpr (Nat.sub_le ..)
  change (cost b k:ℝ)*(2*Real.log F.period*((z.2-1:ℕ):ℝ)) + -(P:ℝ)*z.2 ≤ -2*z.2
  linarith only [mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg (α := ℝ) z.2),
    mul_le_mul_of_nonneg_left hle
      (show 0 ≤ (cost b k:ℝ)*(2*Real.log F.period) by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
