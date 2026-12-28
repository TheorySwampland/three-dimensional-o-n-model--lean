module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit.Square
import Mathlib.Analysis.Real.Sqrt

/-! A bound on the second moment of each ordinary bridge gives a
signed bound after averaging over the nearby endpoint. The two
volume thresholds may be different, as may those for each label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange

open Critical Filter NonGaussian Bridge
open StatisticalMechanics.PhaseDiagram
open Current.Twist.Row
open Collision.Fusion (A B)


variable (β : Band) {x x' u v : Site} {D V Y : Finset Site} {M L : ℝ}
local notation "ν" => XY.freeState (β:ℝ)

def Timed (β : Band) (D : Finset Site) (x v : Site) (M : ℝ) : Prop :=
  ∀ᶠ N in atTop, Label.second (freeGraph (in_band β.property).1.le (box N)) 1 D
    (Arrival.place N 0) (Arrival.place N 0 x) (Arrival.place N 0 v) ≤ M

theorem response (h : twoPoint ν (x-u) ≤ L) :
    ∀ᶠ N in atTop, Bridge.response (freeGraph (in_band β.property).1.le (box N)) 1 (Arrival.place N 0 x)
      (Arrival.place N 0 u) ≤ L := by
  filter_upwards [placed x,placed u] with N hx hu
  have he := Arrival.response_le (in_band β.property).1.le le_rfl (Arrival.place N 0 x) (Arrival.place N 0 u)
  rw [hx,hu,← neg_sub x u,spinTwoPoint_neg (XY.freeState_stationary (in_band β.property).1.le)] at he
  exact he.trans h

theorem mark (hy : Y ⊆ D) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hx : twoPoint ν (x-u) ≤ L) (hx' : twoPoint ν (x'-u) ≤ L)
    (h : Timed β D x v M) (h' : Timed β D x' v M) :
    (∑ y ∈ Y, excess ν x x' u v y) ≤ Real.sqrt (fourPoint ν x x' u v * (2*L*M)) := by
  refine le_of_tendsto (tendsto_finsetSum Y fun y _ => tendsto_finiteExcess (in_band β.property).1.le x x' u v y) ?_
  filter_upwards [(eventually_all_finset Y).mpr fun y _ => volume (in_band β.property).1.le x x' u v y,
    response β hx, response β hx', h, h', placed x, placed x', placed u, placed v]
    with N he h₀ h₁ ht ht' ha ha' hu hv
  let G := freeGraph (in_band β.property).1.le (box N)
  let P := Arrival.place N 0
  have hi := Visit.marked_square G (P x) (P x') (P u) (P v) zero_le_one le_rfl hy P
  refine (Finset.sum_le_sum he).trans (Real.le_sqrt_of_sq_le (hi.trans ?_))
  have hf : Arrival.four G (P x) (P x') (P u) (P v) 1 ≤ fourPoint ν x x' u v := by
    have hj := Arrival.four_le_free (in_band β.property).1.le (P x) (P x') (P u) (P v)
    unfold P at hj
    rwa [ha,ha',hu,hv] at hj
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Arrival.four_nonneg ..))
    (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ 2*L*M))
  rw [two_mul, add_mul]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left ht (response_nonneg ..)).trans
      (mul_le_mul_of_nonneg_right h₁ hM))
    ((mul_le_mul_of_nonneg_left ht' (response_nonneg ..)).trans
      (mul_le_mul_of_nonneg_right h₀ hM))

theorem timed (hy : Y ⊆ D) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hx : twoPoint ν (x-u) ≤ L) (hx' : twoPoint ν (x'-u) ≤ L)
    (h : ∀ v ∈ V, Timed β D x v M) (h' : ∀ v ∈ V, Timed β D x' v M) :
    (∑ v ∈ V, ∑ y ∈ Y, excess ν x x' u v y) ≤
      Real.sqrt ((∑ v ∈ V, fourPoint ν x x' u v) * (V.card * (2*L*M))) := by
  have hf (v : Site) := fourPoint_nonneg (in_band β.property).1.le x x' u v
  have hp (_ : Site) : 0 ≤ 2*L*M := by positivity
  refine (Finset.sum_le_sum fun v hv =>
    (mark β hy hL hM hx hx' (h v hv) (h' v hv)).trans_eq (Real.sqrt_mul (hf v) _)).trans ?_
  have hs := Real.sum_sqrt_mul_sqrt_le V hf (g := fun _ => 2*L*M) hp
  rw [Finset.sum_const,nsmul_eq_mul,← Real.sqrt_mul (Finset.sum_nonneg fun i _ => hf i)] at hs
  exact hs

theorem timed_scale {j R : ℕ} {C K : ℝ} (hy : Y ⊆ box (2^j/4))
    (hR : 0 < R) (hC : 1 ≤ C) (hK : 0 < K)
    (hx : twoPoint ν (x-u) ≤ C * A ν R) (hx' : twoPoint ν (x'-u) ≤ C * A ν R)
    (h : ∀ v ∈ V, Timed β (box (2^j/4)) x v
      (K * A ν R * (((2:ℝ)^j)^3 * B ν (2^j))^2))
    (h' : ∀ v ∈ V, Timed β (box (2^j/4)) x' v
      (K * A ν R * (((2:ℝ)^j)^3 * B ν (2^j))^2)) :
    (∑ v ∈ V, ∑ y ∈ Y, excess ν x x' u v y) ≤
      Real.sqrt ((∑ v ∈ V, fourPoint ν x x' u v) *
        ((V.card:ℝ) * (2*C*K) * A ν R ^ 2 * (((2:ℝ)^j)^3 * B ν (2^j))^2)) := by
  have ha := (Return.Active.band β).A_pos hR
  have hc := zero_lt_one.trans_le hC
  refine (timed β hy (by positivity) (by positivity) hx hx' h h').trans_eq ?_
  congr 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange
end
