module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Channel

/-! Choose the template power first. Passing to sufficiently large common
powers then accommodates a finite collection of auxiliary charts and the
computational reporting channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open Filter

variable {J A : Type*} [Fintype J] [Fintype A]

/-- The auxiliary scales are powers of three with positive exponents `d j`.
Each may impose its own eventual restriction on the new exponent. -/
def Compatible (d : J → ℕ) (aux : J → ℕ → Prop) (b : ℕ) : Prop :=
  ∀ j, ∃ k > 0, b = ((3:ℕ) ^ d j) ^ k ∧ aux j k

private theorem cofinal {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => d * n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hd) tendsto_id

theorem compatible_power {d : J → ℕ} (hd : ∀ j, 0 < d j) {aux : J → ℕ → Prop}
    (ha : ∀ j, ∀ᶠ k in atTop, aux j k) {m : ℕ} (hm : 0 < m) {P : ℕ → Prop}
    (hp : ∀ᶠ k in atTop, P k) :
    ∃ k > 0, P k ∧ Compatible d aux (((3:ℕ) ^ m) ^ k) := by
  let D := ∏ j, d j
  have hD : 0 < D := Finset.prod_pos (fun j _ => hd j)
  have he : ∀ᶠ n : ℕ in atTop, Compatible d aux (((3:ℕ) ^ m) ^ (D * n)) := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨l, hl⟩ : d j ∣ D := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
    have hl' : 0 < l := Nat.pos_of_ne_zero fun h => by
      rw [hl, h, mul_zero] at hD
      exact lt_irrefl _ hD
    have ht := cofinal (Nat.mul_pos hm hl')
    filter_upwards [ht.eventually (ha j), ht.eventually (eventually_gt_atTop 0)] with n hn hn'
    refine ⟨_, hn', ?_, hn⟩
    rw [← pow_mul, ← pow_mul, hl, ← mul_assoc, mul_comm m (d j * l),
      mul_assoc (d j) l m, mul_comm l m, mul_assoc]
  obtain ⟨n, hn, hp', he'⟩ :=
    (((cofinal hD).eventually (eventually_gt_atTop 0)).and
      (((cofinal hD).eventually hp).and he)).exists
  exact ⟨_, hn, hp', he'⟩

/-- Both powers and the channel are chosen at the base point. The
admissibility of the channel can depend on the chosen template power. -/
theorem choose_channel {d : J → ℕ} (hd : ∀ j, 0 < d j) {aux : J → ℕ → Prop}
    (ha : ∀ j, ∀ᶠ k in atTop, aux j k) (template : ℕ → Prop)
    (admissible : ∀ _B b : ℕ, Channel b A → Prop)
    (ht : ∀ᶠ m : ℕ in atTop, template (3 ^ m))
    (hk : ∀ m : ℕ, 0 < m → template (3 ^ m) →
      ∀ᶠ k : ℕ in atTop, ∃ K, admissible (3 ^ m) ((3 ^ m) ^ k) K) :
    ∃ m > 0, template (3 ^ m) ∧ ∃ k > 0, Compatible d aux ((3 ^ m) ^ k) ∧
      ∃ K, admissible (3 ^ m) ((3 ^ m) ^ k) K := by
  obtain ⟨m, hm, ht'⟩ := ((eventually_gt_atTop 0).and ht).exists
  obtain ⟨k, hk', hK, hc⟩ := compatible_power hd ha hm (hk m hm ht')
  exact ⟨m, hm, ht', k, hk', hc, hK⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
