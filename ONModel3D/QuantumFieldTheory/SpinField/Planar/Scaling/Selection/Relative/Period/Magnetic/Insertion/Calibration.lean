module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Value
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Column
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Calibrate each leg by a unit pair at its own radius. This cancels the common slot correction and the derivative of every individual magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology


attribute [local instance] jetGroup jetSpace jetComplete
variable {q n : ℕ}

private theorem halve (x : Jet ℂ n) : (1/2:ℝ) • (x+x) = x := by
  rw [← two_smul ℝ,smul_smul,one_div,inv_mul_cancel₀ two_ne_zero,one_smul]

private theorem calibrate_pair {X Z : Jet ℂ (n+1)} {F C : ℕ → Jet ℂ n}
    (he : Z^2 * X = 1)
    (h : Value (fun d => F d + (2:ℕ) • (C d * Jet.project n X)) (Jet.dot n X)) :
    Value (fun d => (1/2:ℝ) • ((Jet.project n Z)^2 * F d) + C d)
      (-(Jet.dot n Z * (Jet.project n Z * Jet.project n X))) := by
  have hz : Jet.dot (F := ℂ) n 1 = 0 := by
    have hh := Jet.dot_mul (F := ℂ) (n := n) 1 1
    rw [one_mul,map_one (Jet.project n),mul_one,one_mul] at hh
    exact left_eq_add.mp hh
  have ha : (Jet.project n Z)^2 * Jet.project n X = 1 := by rw [← map_pow,← map_mul,he,map_one]
  have hd := congrArg (Jet.dot n) he
  rw [Jet.dot_mul,pow_two,Jet.dot_mul,map_mul,hz] at hd
  have hc : (1/2:ℝ) • (Jet.project n Z ^ 2 * Jet.dot n X) =
      -(Jet.dot n Z * (Jet.project n Z * Jet.project n X)) := by
    have hh : Jet.project n Z ^ 2 * Jet.dot n X =
        -(Jet.dot n Z * (Jet.project n Z * Jet.project n X)) +
          -(Jet.dot n Z * (Jet.project n Z * Jet.project n X)) := by
      rw [pow_two,eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hd)]
      ring
    rw [hh,halve]
  have hg (d : ℕ) : (1/2:ℝ) • (Jet.project n Z ^ 2 * (F d + (2:ℕ) • (C d * Jet.project n X))) =
      (1/2:ℝ) • (Jet.project n Z ^ 2 * F d) + C d := by
    rw [two_smul,mul_add,smul_add,mul_add,halve,mul_left_comm,ha,mul_one]
  have hv := (h.times (Jet.project n Z^2)).scale (1/2)
  simpa only [hg,hc] using hv

theorem calibrate {X Z : Fin q → Jet ℂ (n+1)} {K : Jet ℂ (n+1)}
    {F C : ℕ → Jet ℂ n} {I : Fin q → ℕ → Jet ℂ n}
    (h : Value (fun d => F d + q • (C d * Jet.project n K)) (Jet.dot n K))
    (he : ∀ i, Z i ^ 2 * X i = 1)
    (hp : ∀ i, Value (fun d => I i d + (2:ℕ) • (C d * Jet.project n (X i))) (Jet.dot n (X i))) :
    let P := ∏ i, Jet.project n (Z i)
    Value (fun d => P * F d - (P * Jet.project n K) *
        ∑ i, (1/2:ℝ) • (Jet.project n (Z i)^2 * I i d))
      (Jet.dot n ((∏ i, Z i) * K)) := by
  intro P
  let y (i : Fin q) := Jet.dot n (Z i) * (Jet.project n (Z i) * Jet.project n (X i))
  let f (i : Fin q) (d : ℕ) := (1/2:ℝ) • (Jet.project n (Z i)^2 * I i d)
  have hs := value_sum univ (v := fun i d => f i d + C d) (u := fun i => -y i)
    fun i _ => calibrate_pair (he i) (hp i)
  have hh := (h.times P).sub (hs.times (P * Jet.project n K))
  have h₀ : Jet.dot n (∏ i, Z i) = ∑ i, P * y i := by
    rw [dot_prod]
    refine sum_congr rfl fun i _ => ?_
    have hz : Jet.project n (Z i)^2 * Jet.project n (X i) = 1 := by
      rw [← map_pow,← map_mul,he,map_one]
    unfold P y
    rw [sdiff_singleton_eq_erase,← mul_prod_erase univ (fun k => Jet.project n (Z k)) (mem_univ i)]
    conv_rhs =>
      rw [show ∀ a b c d : Jet ℂ n, a*b*(c*(a*d)) = c*b*(a^2*d) from by intros; ring,hz,mul_one]
  have h₁ : P * Jet.dot n K - P * Jet.project n K * ∑ i, -y i = Jet.dot n ((∏ i, Z i) * K) := by
    rw [Jet.dot_mul,h₀,map_prod,sum_neg_distrib,← mul_sum]
    change P * _ - _ = _ + P * _
    ring
  have h₂ (d) : P * (F d + q • (C d * Jet.project n K)) -
      P * Jet.project n K * ∑ i, (f i d + C d) =
      P * F d - P * Jet.project n K * ∑ i, f i d := by
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
    ring
  simpa only [h₁,h₂] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
