module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Drive.Remote.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Payment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite logarithmic window absorbs the reciprocal parent weight by increasing the requested precision. Both marked rings and unmarked items are charged to the size of the padded diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Remote

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled Weight)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open Time (extent Margin Enclosed Fits)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {p : Hulled} {j : ℕ} {y : Point 2} {δ : ℝ} {b : Bool}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048

open Meet (PositiveScale window depth)

def fee (F : Frame κ) := |log F.cost| + |log (Flow.markPrice F.ratio.val)|

theorem fee_nonneg (F : Frame κ) : 0 ≤ fee F := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem sizes (F : Frame κ) (v : Flow.Family) :
    (v.1:ℝ) ≤ F.diagram.size v ∧ (Flow.count v.2:ℝ) ≤ F.diagram.size v := by
  have hg := Volume.nonneg (fun i => (v.2 i).center) (fun i => (v.2 i).first)
    (Flow.breadth F.ratio.val v.2)
  have hn := Nat.cast_nonneg (α := ℝ) v.1
  have hm := Nat.cast_nonneg (α := ℝ) (Flow.count v.2)
  change (v.1:ℝ) ≤ Flow.expense F.ratio.val v.2 ∧ _ ≤ Flow.expense F.ratio.val v.2
  rw [Flow.expense,Fintype.card_fin,Flow.gaps]
  constructor <;> linarith only [hn,hm,mul_nonneg (Flow.gapRate_pos F.ratio.val).le hg]

private theorem expenditure {n : ℕ} {S x : ℝ} (hn : (n:ℝ) ≤ S) :
    -|x| * S ≤ n*x := by
  rw [neg_mul]
  calc
    _ ≤ -(|x| * n) := neg_le_neg (mul_le_mul_of_nonneg_left hn (abs_nonneg x))
    _ = n*(-|x|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (neg_abs_le x) (Nat.cast_nonneg _)

theorem floor (F : Frame κ) (α : Wide) (v : Flow.Family) :
    exp (-(fee F * F.diagram.size v)) ≤ F.diagram.level α v := by
  let z := F.diagram.size v
  let c := Flow.markPrice F.ratio.val
  have hz : 0 ≤ z := zero_le_one.trans (Flow.expense_nonneg F.ratio.val v.2)
  have hc := Flow.markPrice_pos F.ratio.property
  have hs := sizes F v
  refine le_trans (Real.exp_le_exp.mpr (show -(fee F * z) ≤
    v.1 * log F.cost + Flow.count v.2 * log c + α.val * z by
      unfold fee
      linarith only [expenditure (x := log F.cost) hs.1,expenditure (x := log c) hs.2,
        mul_nonneg α.nonneg hz])) ?_
  rw [Real.exp_add,Real.exp_add,Real.exp_natCast_mul,Real.exp_natCast_mul,
    Real.exp_log F.cost_pos,Real.exp_log hc]
  exact le_rfl

theorem price_bound (h : Margin F δ) (α : Wide) (b : Bool) {Z : ℝ}
    (hp : F.diagram.size (Flow.pad p.1 p.2) ≤ Z) :
    price F α δ b p ≤ exp (fee F * Z) := by
  have hz : 0 ≤ Z := (zero_le_one.trans (Flow.expense_nonneg ..)).trans hp
  have he : exp (-(δ * extent F p)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h.pos.le (Time.height_nonneg ..)))
  cases b
  · rw [price_false]
    exact he.trans (Real.one_le_exp (mul_nonneg (fee_nonneg F) hz))
  rw [price]
  refine (div_le_div₀ zero_le_one he (Real.exp_pos _)
    (show exp (-(fee F * Z)) ≤ (old F true).level α p from
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hp (fee_nonneg F)))).trans
        (floor F α _))).trans_eq ?_
  rw [Real.exp_neg,one_div,inv_inv]

theorem payout {l : Filter ℕ} {w : ℕ → ℝ} (hw : PositiveScale l w)
    (h : Margin F δ) (α : Wide) (L : ℝ) (M : ℕ) :
    ∃ R ≥ M, ∀ᶠ s in l, ∀ p : Hulled, F.diagram.size (Flow.pad p.1 p.2) ≤ L * window w s →
      ∀ b : Bool, price F α δ b p * w s ^ R ≤ w s ^ M := by
  obtain ⟨n,hn⟩ := exists_nat_ge (fee F * L)
  refine ⟨n+(M+1),by omega,?_⟩
  have he := hw.growth n (g := fun s => fee F * L * window w s)
    (hw.large.mono fun _ hs => mul_le_mul_of_nonneg_right hn (zero_le_one.trans hs))
  filter_upwards [he,hw.pos,Exterior.Charge.absorb hw (exp n) M] with s hs hp ha p hv b
  refine le_trans (mul_le_mul_of_nonneg_right (price_bound h α b hv) (by positivity)) ?_
  rw [← mul_assoc (fee F),pow_add,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hs (pow_pos hp _).le).trans ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Remote
end
