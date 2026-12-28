module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Average
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Record
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Comparison

/-! A positive density of defective, approximately marked radii
is incompatible with a lower charge ratio at each fixed distance.
This critical test does not require a curvature bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse

open Filter NonGaussian NonGaussian.Budget
open Scaling.Thermal.Length (X in_band)
open Scaling.Thermal.Length.Marked (WidePairs History impossible_of_wide negative)
open Scaling.Thermal.Length.Marked.Series (gap_two)
open IntegerCharge.Growth.History (count)

variable {α ρ H ε C ζ : ℝ} {z : ℕ → ℕ}

private theorem shifted (hα : 0 < α) (hH : 0 < H) {i : ℕ}
    (h : Charge.Regular (X betaChi) (1+α) H (2^i)) :
    Charge.Regular (X betaChi) (1+α)
      ((2:ℝ)^(Real.logb 2 H + (1+α)*2 + (1+α))) (2^(i+2)) := by
  have hb : betaChi ∈ Set.Ioc 0 betaChi := in_band critical.property
  have hp := Scaling.Thermal.Length.positive hb
  have hx := Scaling.Thermal.Length.mono hb
  have hm := dyadicLog_mono hp hx
  have hl {t : ℕ} (ht : t ≤ i) := Long.Range.regular_log (ρ := -(1+α)) hp hH (v := i)
    (by rw [neg_neg]; exact h) ht
  have he : Real.logb 2 H ≥ 0 := by
    simpa only [sub_self,mul_zero,add_zero] using hl (le_refl i)
  apply Qualification.regular_of_log hp hx (by positivity)
  intro j hj
  have hu := hm hj
  rw [Nat.cast_add,Nat.cast_two]
  rcases le_total j i with hji|hji
  · linarith only [hl hji,hm (Nat.le_add_right i 2)]
  · linarith only [hu,he,mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr hji)
      (show 0 ≤ 1+α by positivity)]

theorem obstruct (hα : 0 < α) (hH : 0 < H) (hε : 0 < ε)
    (hρ : 3/2 < ρ) (hρ' : ρ < 3) (hC : 1 ≤ C)
    (hζ : 0 < ζ) (he : ∀ r : ℕ, ζ/2 * (↑(2*8^r:ℕ):ℝ) ≤
      count (bad α H ε) (z r + 2*8^r) (z r + 4*8^r))
    (hp : WidePairs (row z) (marks z (bad α H ε)) α ρ C) : False := by
  have hh : History (row z) (marks z (bad α H ε)) α
      ((2:ℝ)^(Real.logb 2 H + (1+α)*2 + (1+α))) :=
    Eventually.of_forall fun k hk => shifted hα hH (i := index z k) hk.2.1
  obtain ⟨F,hF⟩ := Scaling.Thermal.Length.Return.family (row z)
  obtain ⟨δ,hδ,hg⟩ := gap_two ε hε
  refine impossible_of_wide hF ?_ (dense hζ he) hα (by positivity) hh hρ hρ' hC hp ?_
  · exact fun _ hm => hm.1
  · exact negative hF hδ (Eventually.of_forall fun k hk => hg critical (index z k) hk.2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse
