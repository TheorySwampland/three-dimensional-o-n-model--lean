module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Singleton
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Enclosure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rounded distance is large enough to support a private observation even at the smallest allowed displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

open Critical Filter Finset Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width mem_move_box)
open Survey (Index shell thickness district)
open Relay.Positive (Range)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j r : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {a : Signal.Mark} {σ W : ℝ} {c : Site}
    {i b : Index p}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
local notation "b₀" => (width m:ℝ)
local notation "g₁" => max g 16

open Network
open Meet (PositiveScale window depth)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Real (log)
variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {ε : ℝ}

theorem reduced_le (hσ : 0 < σ) (hw : 0 ≤ W) (a : Signal.Mark) :
    (reduced σ W a).2.1 ≤ a.2.1 :=
  Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) hw)))

theorem reduced_lower (hp : 0 < (reduced σ W a).2.1) :
    (a.2.1:ℝ) ≤ 2*exp (σ*W)*(reduced σ W a).2.1 := by
  have hi := Nat.one_le_cast (α := ℝ) |>.mpr hp
  have ht : (a.2.1:ℝ) * exp (-σ*W) < (reduced σ W a).2.1 + (1:ℝ) :=
    Nat.lt_floor_add_one _
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hi (Real.exp_pos (σ*W)).le]

theorem rounded (h : 1 < b₀) (hs : b₀ ≤ exp (σ*W))
    (hu : a.2.1 ≤ width m * width m^j) {T : ℝ}
    (hl : b₀^j * exp (-T*W) ≤ a.2.1)
    (ht : (T+σ)*W ≤ log b₀ / 3 * j) :
    Range m j (reduced σ W a).2.1 := by
  have hp := zero_lt_one.trans h
  have hh := pow_pos hp j
  let d := (a.2.1:ℝ)*exp (-σ*W)
  have hd : b₀^j*b₀^(-(j:ℝ)/3) ≤ d := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (Real.exp_pos (-σ*W)).le)
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hh.le
    rw [Real.rpow_def_of_pos hp,Real.exp_le_exp]
    linarith only [ht]
  have h₁ : 0 < d := (mul_pos hh (Real.rpow_pos_of_pos hp _)).trans_le hd
  have h₂ : d ≤ b₀^j := by
    unfold d
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm]
    have he := Nat.cast_le (α := ℝ) |>.mpr hu
    rw [Nat.cast_mul,Nat.cast_pow] at he
    exact he.trans (mul_le_mul_of_nonneg_right hs hh.le)
  refine ⟨⟨d/b₀^j,div_pos h₁ hh⟩,(le_div_iff₀ hh).mpr ?_,(div_le_one hh).mpr h₂,?_⟩
  · rw [mul_comm]; exact hd
  change ⌊d⌋₊ = ⌊b₀^j*(d/b₀^j)⌋₊
  rw [mul_div_cancel₀ _ hh.ne']

set_option maxHeartbeats 1600000 in
theorem ranges (hw : PositiveScale l w) (hm : F.period = b₀) (hb : b.unit.val ≤ 1)
    (B : ℕ) (hσ : 0 < σ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l, let j := depth w D s
    ∀ t : F.Tone, F.size t ≤ B*window w s → ∀ u, Ready ε t j u →
    let p := Contact.marks b t j u
    Expense.Record K g j p → ∀ i : Index p, Range m j (reduced σ (window w s) (p.get i)).2.1 := by
  have h := F.period_gt.trans_eq hm
  have hp : 0 < log b₀ / 3 := by have := Real.log_pos h; positivity
  have htop := Real.tendsto_exp_atTop.comp (hw.window_top.const_mul_atTop hσ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    ((Tree.scope F*B+1+σ)/(log b₀/3))] with D hd
  filter_upwards [clearance (ε := ε) (F := F) hw hb B,hw.large,htop.eventually_ge_atTop b₀]
    with s hs hW hv j t ht u hu p hr i
  have hi : 0 < (p.get i).2.1 := (Nat.mul_pos (zero_lt_one.trans hr.base)
    (Nat.mul_pos hr.positive hr.parcel.gaps.2.1)).trans_le (hr.parcel.gaps.2.2.2 i).1
  have hl := hs j t ht u hu i hi
  rw [hm] at hl
  refine rounded h hv (hr.upper i) hl ?_
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hd) (zero_le_one.trans hW),
    mul_le_mul_of_nonneg_left (Meet.lower_depth w D s) hp.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
