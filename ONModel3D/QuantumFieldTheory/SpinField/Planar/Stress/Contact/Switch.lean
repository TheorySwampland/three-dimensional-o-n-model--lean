module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Packet

/-! Telescope a simultaneous change of magnetic weights. Every summand
retains one exact difference and one of the original weights on each
of the other legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n : ℕ} {X : Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {z : Spacing → Spacing} {b : Spacing} {l : Fin n → Fin 2}
    {x : Site} {Y : Fin n → Finset Site} {g h : Fin n → Site → ℝ}

def changeWeight (g h : Fin n → Site → ℝ) (i k : Fin n) : Site → ℝ :=
  if k = i then g i - h i else if k.val < i.val then h k else g k

theorem changeWeight_self (g h : Fin n → Site → ℝ) (i : Fin n) :
    changeWeight g h i i = g i - h i := ite_eq_left rfl

theorem changeWeight_other (g h : Fin n → Site → ℝ) {i k : Fin n} (hk : k ≠ i) :
    changeWeight g h i k = g k ∨ changeWeight g h i k = h k := by
  unfold changeWeight
  rw [ite_eq_right hk]
  split
  · exact .inr rfl
  · exact .inl rfl

theorem packetMoment_zero (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable)
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2) (x : Site)
    (Y : Fin n → Finset Site) {g : Fin n → Site → ℝ}
    (i : Fin n) (hi : g i = 0) : packetMoment ν X z b l x Y g = 0 := by
  have hz (σ : SpinConfiguration 2) : packet z b l Y g σ = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, window])
  simp only [packetMoment, hz, mul_zero, integral_zero]

theorem packetMoment_change (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (z : Spacing → Spacing) (b : Spacing)
    (l : Fin n → Fin 2) (x : Site) (Y : Fin n → Finset Site) (g h : Fin n → Site → ℝ) :
    packetMoment ν X z b l x Y g - packetMoment ν X z b l x Y h =
      ∑ i, packetMoment ν X z b l x Y (changeWeight g h i) := by
  let P (m : ℕ) (i : Fin n) := if i.val < m then h i else g i
  let F (m : ℕ) := packetMoment ν X z b l x Y (P m)
  have he (i : Fin n) : F i.val - F (i.val + 1) =
      packetMoment ν X z b l x Y (changeWeight g h i) := by
    have ho (k : Fin n) (hk : k ≠ i) : P (i.val + 1) k = P i.val k := by
      have hh : k.val < i.val + 1 ↔ k.val < i.val := by omega
      simp [P, hh]
    unfold F
    rw [packetMoment_sub ν hX z b l x Y _ _ i ho]
    congr 1
    funext k
    by_cases hk : k = i
    · subst k
      simp [P, changeWeight]
    · rw [Function.update_of_ne hk]
      exact (ite_eq_right hk).symm
  have h0 : P 0 = g := by funext i; simp [P]
  have hn : P n = h := by funext i; simp [P]
  simp only [← he]
  rw [Fin.sum_univ_eq_sum_range (fun m => F m - F (m+1)), Finset.sum_range_sub' F]
  simp only [F, h0, hn]

theorem packetMoment_change_le (hX : IsBoundedObservable X) {C : ℝ}
    (hc : ∀ i : Fin n, |packetMoment ν X z b l x Y (changeWeight g h i)| ≤ C) :
    |packetMoment ν X z b l x Y g - packetMoment ν X z b l x Y h| ≤ n * C := by
  rw [packetMoment_change ν hX z b l x Y g h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i)

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
