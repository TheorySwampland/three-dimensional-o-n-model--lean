module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Plateau
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Alternative

/-! The same endpoint can be both a flat charge scale and a
contact scale. Use a sufficiently long plateau to absorb the cost
of moving the normalizing radius to the middle of a thin window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Filter Axis
open IntegerCharge.Growth.History (State)

variable {ν : State} {M : ℝ}

private theorem mass_at_left (hν : IsFreeBoundaryState betaChi ν)
    {m n j i : ℕ} (hM : 0 < M)
    (hw : volumeWeight ν i ≤ M * volumeWeight ν (i+n))
    (hs : ((m:ℝ)+1) * volumeWeight ν (i+n) ≤
      8192*M*(Charge.mass ν (2^(i+n)) - Charge.mass ν (2^j)))
    (hm : 8192*M*((n:ℝ)+2) * (27*((2:ℝ)^(2*n))^3) * M ≤ (m:ℝ)+1) :
    27*((2:ℝ)^(2*n))^3 * volumeWeight ν i ≤
      1 / ((n:ℝ)+1) * Charge.mass ν (2^i) := by
  let B := 27*((2:ℝ)^(2*n))^3
  have hp : 0 < B := by unfold B; positivity
  have h₁ := (mul_le_mul_of_nonneg_right hm (weight_pos hν (i+n)).le).trans hs
  have h₂ := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 8192*M*((n:ℝ)+2)*B)
  have h₃ : ((n:ℝ)+2) * (B * volumeWeight ν i) ≤ Charge.mass ν (2^(i+n)) := by
    apply le_of_mul_le_mul_left _ (show 0 < 8192*M by positivity)
    change 8192*M*((n:ℝ)+2)*B*M*volumeWeight ν (i+n) ≤ _ at h₁
    linarith only [h₁,h₂,mul_pos hM (Charge.mass_pos hν (2^j))]
  have h₄ : Charge.mass ν (2^(i+n)) ≤ Charge.mass ν (2^i) + B * volumeWeight ν i := by
    refine (shell_step hν i n).trans (add_le_add_right ?_ _)
    apply mul_le_mul_of_nonneg_right _ (weight_pos hν i).le
    unfold B
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ one_le_two (by omega)) _) (by norm_num)
  rw [one_div,le_inv_mul_iff₀ (by positivity)]
  change ((n:ℝ)+1) * (B * volumeWeight ν i) ≤ _
  linarith only [h₃,h₄]

theorem flat_window (hν : IsFreeBoundaryState betaChi ν) (hM : 0 < M)
    (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * Charge.mass ν (2^j) ≤ volumeWeight ν j) :
    ∃ v : ℕ → ℕ, Flat ν (fun n => v n + n) (2*M) ∧ ∀ n : ℕ,
      ((2:ℝ)^(v n+2*n))^3 * Charge.axial ν (2^(v n)) ≤
        (1 / ((n:ℝ)+1)) * Charge.mass ν (2^(v n)) ∧
      Charge.mass ν (2^(v n+2*n)) - Charge.mass ν (2^(v n)) ≤
        (1 / ((n:ℝ)+1)) * Charge.mass ν (2^(v n)) := by
  obtain ⟨u,_,hu⟩ := long_interval hν h hM hw
  have he (n : ℕ) : ∃ i : ℕ,
      (∀ k ≤ n, volumeWeight ν (i+n) ≤ 2*M * volumeWeight ν (i+n-k)) ∧
      27*((2:ℝ)^(2*n))^3 * volumeWeight ν i ≤
        (1/((n:ℝ)+1)) * Charge.mass ν (2^i) := by
    obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop n).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop
        (8192*M*((n:ℝ)+2)*(27*((2:ℝ)^(2*n))^3)*M))).exists
    let i := u m + 4*(m+1) - n
    have hi : u m + 4*(m+1) = i+n := by unfold i; omega
    have ht := hu m
    dsimp only at ht
    rw [hi] at ht
    exact ⟨i,fun k hk => (ht.2 _ (by unfold i; omega) (Nat.sub_le ..)).2,
      mass_at_left hν hM (hw i _ (Nat.le_add_right ..)) ht.1 (by linarith only [hm'])⟩
  choose v hv hs using he
  refine ⟨v,fun k => (eventually_ge_atTop k).mono fun n hn => hv n k hn,fun n => ⟨?_,?_⟩⟩
  · have ht := hs n
    have hp := mul_nonneg (by positivity : 0 ≤ ((2:ℝ)^(2*n))^3) (weight_pos hν (v n)).le
    rw [pow_add,mul_pow]
    unfold volumeWeight at ht hp
    linarith only [hp,ht]
  · exact (sub_le_iff_le_add'.mpr (shell_step hν _ _)).trans (hs n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
