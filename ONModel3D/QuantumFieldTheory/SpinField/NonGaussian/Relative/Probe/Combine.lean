module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Full
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Enclosure

/-! Add the first-moment losses before applying the same-sign triangle. The two ordinary probe sets may have arbitrary shapes of the specified size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe

open Filter MeasureTheory Bridge Threshold
open Bridge.Prediction Bridge.Marked
open scoped ENNReal Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Λ : Finset Site} {o : Site} {R r : ℕ} {a b : ↥Λ} {T Y : Finset ↥Λ}
  {m α : ℝ} {q : ↥Λ → ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Critical (slidingConstant slidingConstant_pos)
variable {i L : ℕ} {ρ C ε : ℝ} {x y : Site} {D U V S : Finset Site}
variable {P B : Finset ↥Λ} {c : ℝ}

theorem twice_first (ν : ProbabilityMeasure (SpinConfiguration 2))
    (P B Y : Finset ↥Λ) :
    2 * (∑ a ∈ P, first ν a.val (points B) (points Y)) =
      ∑ y ∈ Y, ∑ a ∈ P, ∑ b ∈ B, fourPoint ν y.val y.val a.val b.val := by
  simp only [first,points_total,Finset.mul_sum,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  rw [Finset.sum_comm (s := Y)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem twice_mark (q : ↥Λ → ℝ) (P B Y : Finset ↥Λ) :
    2 * (∑ a ∈ P, Trial.markMass G q a B Y) =
      ∑ y ∈ Y, ∑ a ∈ P, ∑ b ∈ B, pairResponse G q a b y := by
  rw [Finset.mul_sum,Finset.sum_comm (s := Y)]
  exact Finset.sum_congr rfl fun _ _ => Trial.twice_markMass ..

theorem combine (hν : IsFreeBoundaryState betaChi ν)
    (hc : 0 < c) (hm : 0 < m) (hP : P.card ≤ R^3)
    (hY : Y.card = R^3)
    (hl : ∀ y ∈ Y, c * boxSum ν R * m ≤ ∑ a ∈ P, ∑ b ∈ B,
      fourPoint ν y.val y.val a.val b.val)
    (he : ∀ a ∈ P, first ν a.val (points B) (points Y) ≤
      Trial.markMass G q a B Y + c/4 * boxSum ν R * m) :
    c/2 * (R:ℝ)^3 * boxSum ν R * m ≤
      ∑ y ∈ Y, ∑ a ∈ P, ∑ b ∈ B, pairResponse G q a b y := by
  have hx := boxSum_pos hν R
  have ha := Finset.sum_le_sum hl
  rw [Finset.sum_const,hY,nsmul_eq_mul,Nat.cast_pow,← twice_first] at ha
  have hb := Finset.sum_le_sum he
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hb
  have hw := mul_le_mul_of_nonneg_right (show (P.card:ℝ) ≤ (R:ℝ)^3 by exact_mod_cast hP)
    (by positivity : 0 ≤ c/4 * boxSum ν R * m)
  rw [← twice_mark]
  linarith only [ha,hb,hw]

theorem lifted_lower (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ U V : Finset Site, U ⊆ box (8*R) → V ⊆ box (8*R) → Large R U → Large R V →
      c ≤ ∑ x ∈ U, ∑ y ∈ V, fourPoint ν 0 0 x y)
    (x : Site) (hp : (R:ℝ)^3 / 4 ≤ P.card) (hb : (R:ℝ)^3 / 4 ≤ B.card)
    (hu : ∀ a ∈ P, a.val-x ∈ box (8*R)) (hv : ∀ b ∈ B, b.val-x ∈ box (8*R)) :
    c ≤ ∑ a ∈ P, ∑ b ∈ B, fourPoint ν x x a.val b.val := by
  have ht := translate hν h (U := points P) (V := points B) x
    (fun z hz => by obtain ⟨u,ht,rfl⟩ := Finset.mem_image.mp hz; exact hu u ht)
    (fun z hz => by obtain ⟨v,ht,rfl⟩ := Finset.mem_image.mp hz; exact hv v ht)
    (by rwa [Large,points_card]) (by rwa [Large,points_card])
  simpa only [points_total] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe
end
