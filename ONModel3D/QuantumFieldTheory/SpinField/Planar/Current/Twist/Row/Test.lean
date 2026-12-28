module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Reach
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! The same single-root test as on the thermal graphs, with test
height `sqrt (boxDensity ν t)`. No separate field-line law is needed:
the visit before first contact with the ghost pays every finite prefix. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open PhaseDiagram.Threshold (Side Cube project)
open Susceptibility.Average (Rotor)
open Current.Field (rotor)
open Scaling.Thermal.Length

variable {P : Side} {h m : ℝ}

theorem hole_graph (P : Side) (hh : 0 ≤ h) (A : Finset (Cube P)) :
    (hole (rotor P hh) A).graph = Weak.ghost (rotor P hh).base Aᶜ hh := by
  have he : (hole (rotor P hh) A).f = Scaling.Thermal.Ring.Patch.field Aᶜ h := by
    funext x
    by_cases hx : x ∈ A <;> simp [hole,rotor,Scaling.Thermal.Ring.Patch.field,hx]
  unfold Rotor.graph Weak.ghost Rotor.rate
  congr 2

theorem hole_field {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (R : Rotor V E) (A : Finset V) {q : V → ℝ} (hu : q ≤ 1) (i : V) :
    Bridge.response (hole R A).graph (Source.table q 1) (some i) none ≤ R.moment i 1 := by
  refine (field_le (hole R A) hu i).trans ?_
  have h := hole_rate R A (1 : V → ℝ)
  rw [Rotor.weaken_one,Rotor.weaken_one] at h
  exact FixedCenter.Four.Word.fourier_mono _ (hole R A).rate_nonneg h _

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def Tests (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ L : ℕ, 2 ≤ L ∧ ∃ K : ℝ, 0 < K ∧ ∀ t : ℕ, 1 ≤ t →
    ∀ᶠ P : Side in atTop,
      let G := (rotor P (show 0 ≤ (0:ℝ) from le_rfl)).base
      ∀ z : Cube P, let S := ball ((L+1)*t) z
        ∀ y ∈ S, (∃ x ∉ S, G.jump x y ≠ 0) → ∀ q, Fresh S q →
          Source.Field G q y (ball (L*t) z)ᶜ (fun x => x ∈ ball t z)
            (fun x => x ∈ ball (3*t) z) (Real.sqrt (boxDensity ν t))
            (K * ((∑ i ∈ ball (3*t) z, Bridge.response G q y i) / (ball (3*t) z).card))

theorem Tests.root (hT : Tests ν) (hν : IsFreeBoundaryState betaChi ν) : SingleRoot ν := by
  obtain ⟨L,hL,K,hK,ht⟩ := hT
  refine ⟨L,K,hK, fun t hs h hh m hm hm' => ?_⟩
  filter_upwards [ht t hs, Susceptibility.Kernel.tendsto_side.eventually
    (eventually_gt_atTop (2*t))] with P hp hP
  let R := rotor P hh.le
  intro hu z
  dsimp only
  intro y hy he q hq n
  let A := ball (L*t) z
  let T := ball (3*t) z
  let S := ball ((L+1)*t) z
  have hS : T ⊆ S := ball_mono z (Nat.mul_le_mul_right t (by omega))
  have hf : Source.Field R.base q y Aᶜ (fun x => x ∈ ball t z) (fun x => x ∈ T)
      (Real.sqrt (boxDensity ν t)) (K * ((∑ i ∈ T, Bridge.response R.base q y i) / T.card)) :=
    hp z y hy he q hq
  have hle : ∀ x, x ∈ T →
      Bridge.response (Weak.ghost R.base Aᶜ hh.le) (Source.table q 1) (some x) none ≤ m := by
    rw [← hole_graph P hh.le A]
    exact fun x _ => (hole_field R A hq.2.1 x).trans ((magnet_one P hh.le x).le.trans hu)
  have hl := hf h hh.le 1 one_pos le_rfl m hm
    (by rw [Real.sqrt_one,mul_one]; exact Real.le_sqrt_of_sq_le hm') hle
  rw [← hole_graph P hh.le A, Real.sq_sqrt (boxDensity_pos hν hs).le, boxDensity,
    ← mul_div_assoc, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hs) 3)] at hl
  have htx : (t:ℝ)^3 ≤ (T.card : ℝ) := (ball_lower hP z).trans
    (Nat.cast_le.mpr (Finset.card_le_card (ball_mono z (by omega : t ≤ 3*t))))
  have hi : 0 < (T.card : ℝ) := (pow_pos (Nat.cast_pos.mpr hs) 3).trans_le htx
  have ha : ((∑ i ∈ T, Bridge.response R.base q y i) / T.card) * (t:ℝ)^3 ≤
      ∑ i ∈ S, Bridge.response R.base q y i := by
    refine (mul_le_mul_of_nonneg_left htx (div_nonneg
      (Finset.sum_nonneg fun _ _ => Bridge.response_nonneg ..) hi.le)).trans ?_
    rw [div_mul_cancel₀ _ hi.ne']
    exact Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Bridge.response_nonneg ..)
  have hc := Reach.touch_le (hole R A) (ball t z) n y hq.1 hq.2.1
  refine (mul_le_mul_of_nonneg_left hc (boxSum_pos hν t).le).trans ?_
  have hv := mul_le_mul_of_nonneg_left hl ((hole R A).Z_pos q).le
  have hw := mul_le_mul_of_nonneg_left ha (mul_nonneg
    (mul_nonneg hK.le hm.le) ((hole R A).Z_pos q).le)
  change boxSum ν t * ((hole R A).Z q * _) ≤ K * m * ((hole R A).Z q * ∑ i ∈ S,
    Bridge.response R.base q y i)
  linarith only [hv,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
