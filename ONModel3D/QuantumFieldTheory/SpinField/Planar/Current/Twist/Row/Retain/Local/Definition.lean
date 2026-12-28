module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Medium
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Vertex

/-! Local tests and time bounds on the panel of a charted finite graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open Long.Cone.State (Window place)
open Long.Cone.Order (Calm Windows Medium)
open Height.Wave (Space)
open Relative (duration duration_pos)
open NearLeg (width)
open Arrival
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {M v : ℕ}
  {φ : Space → ℝ} {R p C : ℝ} {l : List (Space → ℝ)}

/-- Leg and mark comparisons at full radii inside the finite panel. -/
structure Legs (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (S : Arrival) : Prop where
  pair : ∀ x ∈ S.panel v, ∀ y ∈ S.panel v,
    |response S.graph 1 x y - twoPoint ν (S.loc x - S.loc y)| ≤
      Threshold.axial ν (2^v) / ((v:ℝ)+1)
  marked : ∀ x ∈ S.panel v, ∀ y ∈ S.panel v, ∀ z ∈ S.panel v,
    |pairResponse S.graph 1 x y z - Lattice.vertex ν (S.loc x) (S.loc y) (S.loc z)| ≤
      Threshold.axial ν (2^v) * Qualification.amplitude ν (2^v) / ((v:ℝ)+1)

/-- Calmness of the local ways and the ways through the active vertex. -/
structure Ways (hν : IsFreeBoundaryState betaChi ν) (v : ℕ → ℕ) (S : ℕ → Arrival) (hq : ∀ i, 0 ≤ (S i).q) (𝒰 : Filter ℕ) (ρ : ℝ) : Prop where
  middle : ∀ κ f, Window κ ρ → Window f ρ → Calm 𝒰 (media hν v S hq) ρ (fun i => (media hν v S hq i).spot κ) fun i => (media hν v S hq i).raw f
  ahead : ∀ f, Window f ρ → Calm 𝒰 (media hν v S hq) ρ (source hν v S hq) fun i => (media hν v S hq i).raw f
  behind : ∀ f, Window f ρ → Calm 𝒰 (media hν v S hq) ρ (fun i => (media hν v S hq i).raw f) (source hν v S hq)

/-- One clock is at most a multiple of the relative time in the panel. -/
theorem spent_panel (hν : IsFreeBoundaryState betaChi ν) (h : S.Ready M v) (hM : 16 ≤ M)
    (hR : R < 16) (hφ : Window φ R) {B C : ℝ} (hB : 0 ≤ B) (hb : ∀ x, φ x ≤ B)
    (hC : width ν p v ≤ C * Qualification.amplitude ν (2^v)) {r : S.I → ℝ} (hr : r ≤ S.q) :
    (medium hν v S h.nonneg).spent φ r ≤
      B * C * Marked.unitTime (S.panel v) (duration ν p v) r := by
  have hA := Qualification.amplitude_pos hν (2^v)
  have hw := NearLeg.width_pos hν p v
  have hN : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have hclean := h.clean hM
  have hs : (∑ y, φ (place v S.o (S.loc y)) * (S.q y - r y)) ≤ B * Marked.stay (S.panel v) r := by
    rw [Marked.stay,Finset.mul_sum,← Finset.sum_subset (Finset.subset_univ (S.panel v))
      fun y _ hy => by
        rw [hφ.outside _ (not_le.mp fun hy' => hy (place_panel hR hy')),zero_mul]]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [hclean y hy]
    exact mul_le_mul_of_nonneg_right (hb _) (sub_nonneg.mpr ((hr y).trans (hclean y hy).le))
  have hst : 0 ≤ Marked.stay (S.panel v) r := Finset.sum_nonneg fun y hy =>
    sub_nonneg.mpr ((hr y).trans (hclean y hy).le)
  change (∑ y : S.I, φ (place v S.o (S.loc y)) * (S.q y - r y)) / (((2:ℝ)^v)^3 *
    Qualification.amplitude ν (2^v)) ≤ _
  rw [Marked.unitTime,duration]
  calc _ ≤ B * Marked.stay (S.panel v) r / (((2:ℝ)^v)^3 * Qualification.amplitude ν (2^v)) :=
        div_le_div_of_nonneg_right hs (mul_pos hN hA).le
    _ ≤ _ := by
      rw [mul_div_assoc,mul_assoc B]
      refine mul_le_mul_of_nonneg_left ?_ hB
      rw [mul_div_assoc',div_le_div_iff₀ (mul_pos hN hA) (mul_pos hN hw)]
      have := mul_le_mul_of_nonneg_left hC (mul_nonneg hst hN.le)
      linarith only [this]

/-- Several clocks are at most a power of the relative time in the panel. -/
theorem clocks_panel (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M) (hR : R < 16) (hC : 0 ≤ C)
    (hl : Windows l R) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (h : S.Ready M v),
      width ν p v ≤ C * Qualification.amplitude ν (2^v) → ∀ r : S.I → ℝ, r ≤ S.q →
        (medium hν v S h.nonneg).clocks l r ≤
          K * Marked.unitTime (S.panel v) (duration ν p v) r ^ l.length := by
  induction l with
  | nil => exact ⟨1,zero_le_one,fun S v h _ r _ => by simp [Medium.clocks]⟩
  | cons φ l ih =>
    have hl' : Windows l R := fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)
    have hφ := hl φ List.mem_cons_self
    obtain ⟨K,hK,hk⟩ := ih hl'
    obtain ⟨B,hB,hb⟩ := Long.Cone.Order.Window.bounded hφ
    refine ⟨B*C*K,by positivity,fun S v h hw r hr => ?_⟩
    have h₁ := spent_panel hν h hM hR hφ hB.le hb hw hr
    have h₂ := hk S v h hw r hr
    have h₃ := (medium hν v S h.nonneg).spent_nonneg hφ.nonneg hr
    have h₄ := (medium hν v S h.nonneg).clocks_nonneg (fun ψ hψ => (hl' ψ hψ).nonneg) hr
    calc (medium hν v S h.nonneg).clocks (φ :: l) r =
        (medium hν v S h.nonneg).spent φ r * (medium hν v S h.nonneg).clocks l r := rfl
      _ ≤ (B*C*Marked.unitTime (S.panel v) (duration ν p v) r) *
          (K * Marked.unitTime (S.panel v) (duration ν p v) r ^ l.length) :=
        mul_le_mul h₁ h₂ h₄ (h₃.trans h₁)
      _ = _ := by rw [List.length_cons,pow_succ]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local
end
