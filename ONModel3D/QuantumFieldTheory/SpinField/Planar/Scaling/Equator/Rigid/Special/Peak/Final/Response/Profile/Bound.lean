module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Second
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common power cost for any prescribed number of differentiated
source and endpoint coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Response (Family)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {W : Point 2 → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → Point 2 → ℝ} {r : E}

variable {V : ℝ} {hν : IsFreeBoundaryState betaChi F.ν}



def orders (m : ℕ) := 1 + ∑ j ∈ Finset.range (m+1), orderPrice j

theorem orders_one (m : ℕ) : 1 ≤ orders m :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (order_pos i).le)

theorem orders_le (h : j ≤ m) : orderPrice j ≤ orders m :=
  (Finset.single_le_sum (f := orderPrice) (fun i _ => (order_pos i).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).trans (le_add_of_nonneg_left zero_le_one)

def tariff (m : ℕ) (D A K : ℝ) :=
  orders m * ((2*D)^m*(200*A*budget K*(1+K*243)))

theorem tariff_one (m : ℕ) (hd : 1 ≤ D) (ha : 1 ≤ A) (hk : 1 ≤ K) :
    1 ≤ tariff m D A K := by
  have hp := zero_le_one.trans hk
  exact one_le_mul_of_one_le_of_one_le (orders_one _)
    (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le one_le_two hd))
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ha)
          (budget_one hk)) (le_add_of_nonneg_right (by positivity))))

theorem tariff_bounds (hD : 1 ≤ D) (ha : 1 ≤ A) (hk : 1 ≤ K) (hu : 1 ≤ U)
    (hv : 1 ≤ V) (hj : j ≤ m) :
    let P := tariff m D A K * U^3 * V
    charge m j D A K U ≤ P ∧ gatePrice K (charge m j D A K U) ≤ P ∧
      orderPrice j * ((2*D)^m * V) ≤ P := by
  intro P
  have hd := zero_le_one.trans hD
  have hh := zero_le_one.trans ha
  have hh' := zero_le_one.trans hk
  have hk' := budget_one hk
  have hb := zero_le_one.trans hk'
  have hp := (order_pos j).le
  have ho := orders_le hj
  have hs := zero_lt_one.trans_le (orders_one m)
  have h₁ : 1 ≤ 1+K*243 := le_add_of_nonneg_right (by positivity)
  have h₂ : gatePrice K (charge m j D A K U) ≤ P := by
    refine (le_mul_of_one_le_right (by
      unfold gatePrice charge; positivity) hv).trans ?_
    unfold gatePrice charge P tariff
    refine le_trans (b := (1+K*243)*(orders m*(2*(2*D)^m*
      (100*(A*(budget K*U^3)))))*V) ?_ (le_of_eq (by ring))
    gcongr
  refine ⟨(le_mul_of_one_le_left (by unfold charge; positivity) h₁).trans h₂,h₂,?_⟩
  have h₃ : 1 ≤ 200*A*budget K*(1+K*243) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hk') h₁
  unfold P tariff
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hv)
  exact (mul_le_mul ho (le_mul_of_one_le_right (by positivity) h₃)
    (by positivity) (zero_le_one.trans (orders_one _))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu))

theorem grade (hν : IsFreeBoundaryState betaChi F.ν)
    (ho : Optics.Constants F.ν K) (ha : Rated F (m+1) A) (hq : Family q)
    (hf : 1 ≤ w.f) (he : w.f ≤ w.L)
    (hh : Height w c U (q r)) (hd : Jet (shrink w w.L) q r m D)
    (hD : 1 ≤ D) (hs : Drift F w a (q r) m V) (hV : 1 ≤ V)
    (hj : 0 < j) (hm : j ≤ m) (v : Fin j → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    Grade w c (iteratedFDeriv ℝ j (arrow hν w a hq r) r v)
      (tariff m D A K * U^3 * V) := by
  have hu := hh.size
  have hT := tariff_one m hD ha.1 ho.price.1
  obtain ⟨h₁,h₂,h₃⟩ := tariff_bounds hD ha.1 ho.price.1 hu hV hm
  obtain ⟨h₄,h₅⟩ := first_field hν hh ho ha hq (hd.restrict he) hD hf he hm v hv a
  refine ⟨by positivity,fun y => (h₄ y).trans
    (mul_le_mul_of_nonneg_right h₁ (decay_pos _).le),fun y z hz => ?_,fun y => ?_⟩
  · exact (h₅ y z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ (decay_pos _).le) (rpow_nonneg dist_nonneg _))
  exact (second hν hq (hf.trans he) hd hD hs hj hm v hv y).trans
    (mul_le_mul_of_nonneg_right h₃ (rpow_nonneg (depth_pos _).le _))

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
