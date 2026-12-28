module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Convert
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Tuples

/-! On a finite chart the comparison of a pair with the infinite
lattice loses a factor of two. A good pad therefore gives a lower
bound of one eighth on each radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Chain Relative
open Relative.Probe (frame)
open Relative.Weak (Spaced)
open Threshold (axial)
open StatisticalMechanics.PhaseDiagram XY
open scoped ENNReal

open Adaptive (sum_pairs sum_one weakPrice weakPrice_ofFn)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {r : S.I → ℝ}

theorem pair_response_le (h0 : Indexed S) {u x : S.I} (hx : 1/8 ≤ Real.sqrt (r x)) :
    Real.sqrt (r u) * (state S r).pair (S.loc x) (S.loc u) ≤ 8 * response S.graph r u x := by
  have hp := (state S r).nonneg (evaluation (S.loc x) / evaluation (S.loc u))
  have he : response S.graph r u x = Real.sqrt (r u) * Real.sqrt (r x) * (state S r).pair (S.loc x) (S.loc u) := by
    rw [response_state h0 u x,(state S r).pair_comm]
  rw [he]
  have hu := Real.sqrt_nonneg (r u)
  have hk : 0 ≤ Real.sqrt (r u) * (state S r).pair (S.loc x) (S.loc u) := mul_nonneg hu hp
  nlinarith [mul_le_mul_of_nonneg_left hx hk]

theorem visit_response_le (h0 : Indexed S) {u b x : S.I} (hb : 1/8 ≤ Real.sqrt (r b))
    (hx : 1/8 ≤ Real.sqrt (r x)) (hr : 0 ≤ r) :
    Real.sqrt (r u) * (state S r).visit (S.loc x) (S.loc u) (S.loc b) ≤ 512 * pairResponse S.graph r u b x := by
  have hp := (state S r).nonneg (evaluation (S.loc x) ^ 2 / (evaluation (S.loc u) * evaluation (S.loc b)))
  have hx' : 1/64 ≤ r x := by
    have := mul_le_mul hx hx (by norm_num) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (hr x)] at this
    linarith only [this]
  rw [pairResponse_state h0]
  have hu := Real.sqrt_nonneg (r u)
  have hk : 0 ≤ Real.sqrt (r u) * (state S r).visit (S.loc x) (S.loc u) (S.loc b) := mul_nonneg hu hp
  have h1 : 1/8 * (1/64) ≤ Real.sqrt (r b) * r x := mul_le_mul hb hx' (by norm_num) (Real.sqrt_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h1 hk]

theorem tuple_price_sum (S : Arrival) (J : Relative.Weak.State) (f : Site → Site) (A : Finset S.I) (w : Site)
    (a V : ℝ) (m : ℕ) :
    ∑ t : Fin (m+2) → ↥A, weakPrice J f (List.ofFn fun j => (S.loc (t j).val)) w a V =
      ((m:ℝ)+2) * (A.card:ℝ)^(m+1) * ∑ x ∈ A, a * J.pair (S.loc x) w +
        V⁻¹ * (((m:ℝ)+2) * (A.card:ℝ)^(m+1) * ∑ x ∈ A, a * J.visit (S.loc x) w (f (S.loc x)) +
          ((m:ℝ)+2) * ((m:ℝ)+1) * (A.card:ℝ)^m * ∑ x ∈ A, ∑ y ∈ A, a * J.visit (S.loc x) w (f (S.loc y))) := by
  have h1 : ∑ t : Fin (m+2) → ↥A, ∑ j, a * J.pair (S.loc (t j).val) w =
      ((m:ℝ)+2) * (A.card:ℝ)^(m+1) * ∑ x ∈ A, a * J.pair (S.loc x) w := by
    rw [Finset.sum_comm]
    simp only [sum_one A (fun x => a * J.pair (S.loc x) w) (m+1),Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have h2 : ∑ t : Fin (m+2) → ↥A, ∑ j, ∑ k, a * J.visit (S.loc (t j).val) w (f (S.loc (t k).val)) =
      ((m:ℝ)+2) * (A.card:ℝ)^(m+1) * ∑ x ∈ A, a * J.visit (S.loc x) w (f (S.loc x)) +
        ((m:ℝ)+2) * ((m:ℝ)+1) * (A.card:ℝ)^m * ∑ x ∈ A, ∑ y ∈ A, a * J.visit (S.loc x) w (f (S.loc y)) := by
    have hs (t : Fin (m+2) → ↥A) (j : Fin (m+2)) :
        ∑ k, a * J.visit (S.loc (t j).val) w (f (S.loc (t k).val)) =
          a * J.visit (S.loc (t j).val) w (f (S.loc (t j).val)) +
            ∑ k ∈ Finset.univ.erase j, a * J.visit (S.loc (t j).val) w (f (S.loc (t k).val)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    simp only [hs,Finset.sum_add_distrib]
    rw [sum_pairs A (fun x y => a * J.visit (S.loc x) w (f (S.loc y))) m]
    congr 1
    rw [Finset.sum_comm]
    simp only [sum_one A (fun x => a * J.visit (S.loc x) w (f (S.loc x))) (m+1),Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have h3 : ∑ t : Fin (m+2) → ↥A, V⁻¹ * ∑ j, ∑ k, a * J.visit (S.loc (t j).val) w (f (S.loc (t k).val)) =
      V⁻¹ * ∑ t : Fin (m+2) → ↥A, ∑ j, ∑ k, a * J.visit (S.loc (t j).val) w (f (S.loc (t k).val)) :=
    (Finset.mul_sum _ _ _).symm
  simp only [weakPrice_ofFn,Finset.sum_add_distrib]
  rw [h3,h1,h2]

def nearPrice (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ C : ℝ) (S : Arrival)
    (r : S.I → ℝ) (u : S.I) (i : ℕ) (R : ℝ) (x : S.I) : ℝ :=
  (4 * axial ν (2^i) * ∑ z ∈ ring S i x, pairResponse S.graph r u z x +
    4 * C * NearLeg.width ν ρ i * ((2:ℝ)^i)^3 * Threshold.boxDensity ν (2^i) *
      response S.graph r u x) / R

theorem GoodPads.radius (hν : IsFreeBoundaryState betaChi ν) {v : ℕ}
    (hi : Indexed S) (hf : frame S.o v ⊆ domain S) (hc : Comparable ν S v)
    {A : Finset S.I} {f : Site → Site} {i : ℕ} (hA : GoodPads ν S v r A f i)
    (hr : r ≤ S.q) (hq : S.q ≤ 1) {x : S.I} (hx : x ∈ A) (hp : x ∈ S.panel v) :
    1/8 ≤ Real.sqrt (r x) ∧ 1/8 ≤ Real.sqrt (r (S.P (f (S.loc x)))) := by
  obtain ⟨h1,h2,h3⟩ := hA x hx
  let y := S.P (f (S.loc x))
  have hy : S.loc y = f (S.loc x) := hi.right (hf h1)
  have hb := pair_far hν hc hr (Arrival.mem_panel.mp hp) (hy.symm ▸ h1 : S.loc y ∈ frame S.o v)
    (n := 2^i) (by rw [hy,norm_sub_rev,h2]; push_cast; rfl)
  have hm : 1/8 ≤ Real.sqrt (r x) * Real.sqrt (r y) := by
    rw [response_state hi] at h3
    have ht := h3.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    apply le_of_mul_le_mul_right _ (Threshold.axial_pos hν (2^i))
    linarith only [ht]
  exact ⟨hm.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr ((hr.trans hq) y))),
    hm.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr ((hr.trans hq) x)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
