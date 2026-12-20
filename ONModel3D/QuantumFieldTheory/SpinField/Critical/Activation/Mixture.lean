module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Thinning

/-! Finite activation and retention in os/vector/activate.md (3).
Keep the common positive mass outside the averages so deletion never
requires a ratio on an empty ensemble. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation


variable {α : Type} [DecidableEq α] {A S : Finset α} {x : α}

variable {Z : Finset α → ℝ} {s B θ : ℝ}

def mass (A : Finset α) (Z : Finset α → ℝ) (s : ℝ) : ℝ :=
  ∑ S ∈ A.powerset, s^S.card * Z S

def mix (A : Finset α) (Z : Finset α → ℝ) (s θ : ℝ) (F : Finset α → ℝ) : ℝ :=
  ∑ S ∈ A.powerset, s^S.card * Z S * thin S θ F

omit [DecidableEq α] in
theorem mass_pos (hz : ∀ U ⊆ A, 0 < Z U) (hs : 0 ≤ s) : 0 < mass A Z s := by
  apply Finset.sum_pos' (fun U hU =>
    mul_nonneg (pow_nonneg hs _) (hz U (Finset.mem_powerset.mp hU)).le)
  exact ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _),
    by simpa using hz ∅ (Finset.empty_subset _)⟩

omit [DecidableEq α] in
theorem mass_zero (A : Finset α) (Z : Finset α → ℝ) : mass A Z 0 = Z ∅ := by
  unfold mass
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
  · simp
  intro U _ h
  rw [zero_pow (Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp h)),zero_mul]

theorem mix_zero (A : Finset α) (Z : Finset α → ℝ) (s : ℝ) (F : Finset α → ℝ) :
    mix A Z s 0 F = mass A Z s * F ∅ := by
  simp only [mix,thin_zero,mass,Finset.sum_mul]

theorem mix_one (A : Finset α) (Z : Finset α → ℝ) (s : ℝ) (F : Finset α → ℝ) :
    mix A Z s 1 F = ∑ S ∈ A.powerset, s^S.card * Z S * F S := by
  simp only [mix,thin_one]

theorem mix_const (A : Finset α) (Z : Finset α → ℝ) (s θ c : ℝ) :
    mix A Z s θ (fun _ => c) = mass A Z s * c := by
  simp only [mix,thin_const,mass,Finset.sum_mul]

omit [DecidableEq α] in
theorem mix_mono (hz : ∀ U ⊆ A, 0 < Z U) (hs : 0 ≤ s) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    {F G : Finset α → ℝ} (h : ∀ U ⊆ A, F U ≤ G U) : mix A Z s θ F ≤ mix A Z s θ G :=
  Finset.sum_le_sum fun S hS =>
    mul_le_mul_of_nonneg_left (thin_mono hθ fun U hu => h U (hu.trans (Finset.mem_powerset.mp hS)))
      (mul_nonneg (pow_nonneg hs _) (hz S (Finset.mem_powerset.mp hS)).le)

omit [DecidableEq α] in
theorem mix_add (A : Finset α) (Z : Finset α → ℝ) (s θ : ℝ) (F G : Finset α → ℝ) :
    mix A Z s θ (fun U => F U + G U) = mix A Z s θ F + mix A Z s θ G := by
  simp only [mix,thin,mul_add,Finset.sum_add_distrib]

omit [DecidableEq α] in
theorem mix_const_mul (A : Finset α) (Z : Finset α → ℝ) (s θ c : ℝ) (F : Finset α → ℝ) :
    mix A Z s θ (fun U => c * F U) = c * mix A Z s θ F := by
  have he (S : Finset α) : thin S θ (fun U => c * F U) = c * thin S θ F := by
    simp only [thin,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [mix,he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq α] in
theorem mix_sum {ι : Type} (A : Finset α) (Z : Finset α → ℝ) (s θ : ℝ)
    (D : Finset ι) (F : ι → Finset α → ℝ) :
    mix A Z s θ (fun U => ∑ i ∈ D, F i U) = ∑ i ∈ D, mix A Z s θ (F i) := by
  simp only [mix,thin_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Deletion before retention, the estimate also used for the derivative. -/
theorem InsertionBound.delete_mix (hb : InsertionBound A Z B)
    (hz : ∀ U ⊆ A, 0 < Z U) (hB : 0 ≤ B) (hs : 0 ≤ s) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (G : α → Finset α → ℝ) (hg : ∀ x ∈ A, ∀ U ⊆ A, 0 ≤ G x U) :
    ∑ S ∈ A.powerset, s^S.card * Z S * ∑ x ∈ S, thin (S.erase x) θ (G x) ≤
      s * B * mix A Z s θ (fun T => ∑ x ∈ A, G x T) := by
  have ht (x) (hx : x ∈ A) (U : Finset α) (hu : U ⊆ A) :
      0 ≤ thin U θ (G x) := thin_nonneg hθ fun T hT => hg x hx T (hT.trans hu)
  simpa only [mix,thin_sum] using hb.delete (fun U hu => (hz U hu).le) hB hs
    (fun x U => thin U θ (G x)) ht

theorem InsertionBound.retained (hb : InsertionBound A Z B)
    (hz : ∀ U ⊆ A, 0 < Z U) (hB : 0 ≤ B) (hs : 0 ≤ s) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (G : α → Finset α → ℝ) (hg : ∀ x ∈ A, ∀ U ⊆ A, 0 ≤ G x U) :
    mix A Z s θ (fun T => ∑ x ∈ T, G x (T.erase x)) ≤
      θ * (s * B * mix A Z s θ (fun T => ∑ x ∈ A, G x T)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb.delete_mix hz hB hs hθ G hg) hθ.1)
  rw [mix,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  rw [thin_marked,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
