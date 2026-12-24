module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Successor

/-! The separation multiplier is chosen once for the largest number
of double charges. Induction is on that number, with the number of
ordinary ends allowed to grow in the induction hypothesis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

open MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {s r m n : ℕ} {C : ℝ}
  {x : Site} {X Y : List Site} {P N : List Slot}

private theorem positive_bound (hν : IsFreeBoundaryState β ν) (g : Previous ν s r m n C)
    (h : Admissible r (x::X) Y P N) (hm : X.length + Y.length ≤ m)
    (hn : P.length + N.length ≤ n)
    (ha : magnetic ν s ^ (Y.length+1) / 2 ≤ auxiliary ν s x Y) :
    Bound ν s (2 * (2*(m:ℝ)+n) * C^2) (x::X) Y P N := by
  have ht := transfer_bound hν g h hm hn
  have hx := value_nonneg hν s (x::X) Y P N
  have hm' : (Y.length:ℝ) ≤ m := by exact_mod_cast (by omega : Y.length ≤ m)
  have hn' : (N.length:ℝ) ≤ n := by exact_mod_cast (by omega : N.length ≤ n)
  have hb : 2*(Y.length:ℝ)+N.length ≤ 2*(m:ℝ)+n := by linarith only [hm',hn']
  have hp := magnetic_pos hν s
  have hc := cost_nonneg ν s ((x::X).length+Y.length) (P.length+N.length)
  unfold Bound
  apply le_of_mul_le_mul_right _ (show 0 < magnetic ν s ^ (Y.length+1) / 2 by positivity)
  refine ((mul_le_mul_of_nonneg_left ha hx).trans ht).trans ?_
  exact (mul_le_mul_of_nonneg_right hb (show 0 ≤ C^2 *
    cost ν s ((x::X).length+Y.length) (P.length+N.length) *
      magnetic ν s ^ (Y.length+1) by positivity)).trans_eq (by ring)

private theorem next_level (hν : IsFreeBoundaryState β ν) (g : Previous ν s r m n C)
    (ha : ∀ x Y, Y.length ≤ m → (x::Y).Pairwise (Far r) →
      magnetic ν s ^ (Y.length+1) / 2 ≤ auxiliary ν s x Y) :
    Level ν s r (m+1) n (max C (2 * (2*(m:ℝ)+n) * C^2)) := by
  intro X Y P N hm hn h
  cases X with
  | cons x X =>
    exact (positive_bound hν g h (by simp only [List.length_cons] at hm; omega)
      hn (ha x Y (by simp only [List.length_cons] at hm; omega) h.layout.centers)).mono (le_max_right _ _)
  | nil =>
    cases Y with
    | cons y Y =>
      exact (positive_bound hν g h.flip (by simp only [List.length_cons] at hm; omega)
        (by omega) (ha y [] (by simp) h.flip.layout.centers)).flip.mono (le_max_right _ _)
    | nil =>
      exact (g.level [] [] P N (by simp) (by omega) h).mono (le_max_left _ _)

theorem uniform (hν : IsFreeBoundaryState β ν) (M : ℕ) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ n : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ s : ℕ, 0 < s → Level ν s (L*s) M n K := by
  obtain ⟨L,hL,ha⟩ := auxiliary_lower hν M
  obtain ⟨B,hB,hb⟩ := terminal_bound hν
  suffices h : ∀ m : ℕ, m ≤ M → ∀ n : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ s : ℕ, 0 < s → Level ν s (L*s) m n K from ⟨L,hL,h M le_rfl⟩
  intro m hm
  induction m with
  | zero =>
    intro n
    obtain ⟨K,hK,h⟩ := base_level hν n
    exact ⟨K,hK,fun s hs => h s hs _ (Nat.le_mul_of_pos_left _ (by omega))⟩
  | succ m ih =>
    intro n
    obtain ⟨A,_,h⟩ := ih (by omega) (n+2*m+4)
    let C := max A B
    have hc : 0 < C := hB.trans_le (le_max_right _ _)
    refine ⟨max C (2*(2*(m:ℝ)+n)*C^2), hc.trans_le (le_max_left _ _),fun s hs => ?_⟩
    have g : Previous ν s (L*s) m n C :=
      ⟨Nat.mul_le_mul_right _ hL, (h s hs).mono (le_max_left _ _),
        (hb s hs).mono (le_max_right _ _)⟩
    exact next_level hν g (fun x Y hy => ha s hs x Y (hy.trans (by omega)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label
