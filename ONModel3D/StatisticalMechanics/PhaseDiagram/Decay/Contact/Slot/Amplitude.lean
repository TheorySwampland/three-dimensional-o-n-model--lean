module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot.Trail
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Copies

/-! The slot inequality of plateau/affinity.md (5) for a field and the zero field along one
axis, for the integrals over the amplitudes of spherical spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot

open Filter MeasureTheory
open FixedCenter.Large.Wick FixedCenter.Large.Radial Stiffness.Predict
open Affinity (paths route route_eq paths_mono)
open scoped Topology

section Paths

variable {τ : Type} [DecidableEq τ] {C : τ → τ → ℝ} {β : τ → ℝ}

theorem paths_smul (c : ℝ) (φ : Finset τ → ℝ) (S : Finset τ) :
    paths C β (fun T => c * φ T) S = c * paths C β φ S := by
  simpa using Affinity.paths_add (C := C) (u := β) (φ := φ) (ψ := fun _ => 0) S c 0

theorem route_congr {φ ψ : Finset τ → ℝ} {S : Finset τ} (h : ∀ T ⊆ S, φ T = ψ T) (n : ℕ) :
    ∀ T : Finset τ, T.card = n → T ⊆ S → ∀ k, route C β φ k T = route C β ψ k T := by
  induction n with
  | zero =>
    intro T hT hs k
    obtain rfl := Finset.card_eq_zero.mp hT
    rw [route_eq, route_eq, h _ hs]
    simp
  | succ n ih =>
    intro T hT hs k
    rw [route_eq, route_eq, h _ hs]
    exact congrArg _ (Finset.sum_congr rfl fun l hl => by
      rw [ih _ (by rw [Finset.card_erase_of_mem hl, hT, Nat.add_sub_cancel])
        ((Finset.erase_subset _ _).trans hs) l])

theorem paths_congr {φ ψ : Finset τ → ℝ} {S : Finset τ} (h : ∀ T ⊆ S, φ T = ψ T) :
    paths C β φ S = paths C β ψ S :=
  Finset.sum_congr rfl fun k _ => by
    rw [route_congr h _ _ rfl (Finset.erase_subset _ _) k]

end Paths

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {d f : V → ℝ}
  {e : SpinSpace N} {τ : Type} [Fintype τ] [DecidableEq τ]

/-- The field of strength `s` along the window. -/
def field (e : SpinSpace N) (f : V → ℝ) (s : ℝ) (x : V) : SpinSpace N := (s * f x) • e

/-- The inequality under the integral over the amplitudes. -/
theorem amplitude_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hd : ∀ y, rate J y < d y) {G : V → V → ℝ}
    (hG : ∀ u w : V → ℝ, (∀ x, d x * u x - ∑ y, J x y * u y = w x) → ∀ x, u x = ∑ y, G x y * w y)
    {L : ℕ → List (V → ℝ)} (hL : ∀ n, ∀ y ∈ L n, ∀ s, 0 ≤ y s)
    (hLG : ∀ s t, Tendsto (fun n => blend (L n) s t) atTop (𝓝 (G s t)))
    (hf : ∀ x, 0 ≤ f x) (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) (π : τ → V) (S : Finset τ)
    {r : Finset τ → ℝ} (hr : ∀ T, 0 < r T) :
    let M := fun (s : ℝ) (T : Finset τ) => moment d π T (vacuum J (field e f s))
    let β := fun a => ∑ y, G (π a) y * f y
    √(M 0 S / M t S) * paths (fun a a' => 2 * G (π a) (π a')) β (M t) S ≤
      paths (fun a a' => 2 * G (π a) (π a')) β
        (fun T => (r T * M t T + (r T)⁻¹ * M 0 T) / 2) S := by
  intro M β
  have hG0 (x y : V) : 0 ≤ G x y := ge_of_tendsto (hLG x y) (.of_forall fun n => by
    rw [blend_eq_sum]
    exact List.sum_nonneg fun a ha => by
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp ha
      exact mul_nonneg (hL n y' hy' _) (hL n y' hy' _))
  have hGs (x y : V) : G x y = G y x := tendsto_nhds_unique (hLG x y) (by
    simpa only [blend_comm] using hLG y x)
  have hβ (a : τ) : 0 ≤ β a := Finset.sum_nonneg fun y _ => mul_nonneg (hG0 _ _) (hf y)
  let c (s : ℝ) : ℝ := FixedCenter.Large.Wick.expect (tensor (Fin N) J) (fun p => d p.1)
    (fun ξ => Real.exp (linear (flatten (field e f s)) ξ))
  set A : ℝ := (area N / 2) ^ Fintype.card V with hA'
  have hA : 0 < A := pow_pos (half_pos area_pos) _
  let m (s : ℝ) (T : Finset τ) : ℝ :=
    moments S 0 (fun a k => s * β a * e k) (fun a a' => G (π a) (π a')) (T.disjSum T)
  -- the moments of the slots are the moments of the amplitudes
  have hm (s : ℝ) {T : Finset τ} (hT : T ⊆ S) : m s T * c s = A * M s T := by
    have h1 := moments_amplitude (h := field e f s) hJ hJ0 hd hG hGs π hT 0 (fun _ => 1)
      (T.disjSum T) fun σ ξ => by
        rw [Finset.prod_disjSum, mul_one, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ => (sq _).symm
    have hb : (fun a k => ∑ y, G (π a) y * flatten (field e f s) (y, k)) =
        fun a k => s * β a * e k := by
      funext a k
      simp only [flatten, field, PiLp.smul_apply, smul_eq_mul, β, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hb] at h1
    exact h1
  have hM (s : ℝ) (T : Finset τ) : 0 < M s T := moment_vacuum_pos hJ hJ0 hd π T
  have hc (s : ℝ) : 0 < c s := by
    have h1 := hm s (Finset.empty_subset S)
    have h2 : m s ∅ = 1 := by
      have h3 : (∅ : Finset τ).disjSum (∅ : Finset τ) = ∅ := by simp
      simp only [m, h3, moments, pairing, double, matching_empty, avg_const]
    rw [h2, one_mul] at h1
    rw [h1]
    exact mul_pos hA (hM s ∅)
  have hMm (s : ℝ) {T : Finset τ} (hT : T ⊆ S) : M s T = c s / A * m s T := by
    rw [div_mul_eq_mul_div, eq_div_iff hA.ne', mul_comm, ← hm s hT, mul_comm]
  have hκ (s : ℝ) : 0 < c s / A := div_pos (hc s) hA
  obtain ⟨κ₀, h0, hM0⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ T ⊆ S, M 0 T = κ * m 0 T :=
    ⟨c 0 / A, hκ 0, fun T hT => hMm 0 hT⟩
  obtain ⟨κ₁, h1, hM1⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ T ⊆ S, M t T = κ * m t T :=
    ⟨c t / A, hκ t, fun T hT => hMm t hT⟩
  have hmpos (s : ℝ) : 0 < m s S := by
    have := hM s S
    rw [hMm s subset_rfl] at this
    exact pos_of_mul_pos_right this (hκ s).le
  -- the weights of the slot inequality
  have hmain := Affinity.comparison S 0 hβ (e := fun k => e k)
    (by rw [← EuclideanSpace.real_norm_sq_eq, he, one_pow])
    (C := fun a a' => G (π a) (π a')) (L := fun n => (L n).map fun y a => y (π a))
    (fun n y hy a => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact hL n z hz _)
    (fun a a' => by
      have e1 (M : List (V → ℝ)) : blend (M.map fun y a => y (π a)) a a' = blend M (π a) (π a') := by
        induction M with
        | nil => rfl
        | cons y M ih => simp only [List.map_cons, blend, ih]
      simp only [e1]
      exact hLG _ _)
    ht (r := fun T => r T * √(κ₁ / κ₀))
    (fun T => mul_pos (hr T) (Real.sqrt_pos.mpr (div_pos h1 h0))) (hmpos 0) (hmpos t)
  have hs1 : √(κ₀ * κ₁) * √(κ₁ / κ₀) = κ₁ := by
    rw [← Real.sqrt_mul (by positivity), show κ₀ * κ₁ * (κ₁ / κ₀) = κ₁ ^ 2 by field_simp,
      Real.sqrt_sq h1.le]
  have hs2 : √(κ₀ * κ₁) * (√(κ₁ / κ₀))⁻¹ = κ₀ := by
    rw [← Real.sqrt_inv, inv_div, ← Real.sqrt_mul (by positivity),
      show κ₀ * κ₁ * (κ₀ / κ₁) = κ₀ ^ 2 by field_simp, Real.sqrt_sq h0.le]
  have hs3 : √(M 0 S / M t S) * κ₁ = √(κ₀ * κ₁) * √(m 0 S / m t S) := by
    have h2 : √(κ₀ * κ₁) = √(κ₀ / κ₁) * κ₁ := by
      rw [show κ₀ * κ₁ = κ₀ / κ₁ * κ₁ ^ 2 by field_simp, Real.sqrt_mul (by positivity),
        Real.sqrt_sq h1.le]
    rw [hM0 S subset_rfl, hM1 S subset_rfl, mul_div_mul_comm, Real.sqrt_mul (by positivity), h2]
    ring
  rw [paths_congr (φ := M t) (ψ := fun T => κ₁ * m t T) fun T hT => hM1 T hT, paths_smul,
    ← mul_assoc, hs3, mul_assoc,
    paths_congr (φ := fun T => (r T * M t T + (r T)⁻¹ * M 0 T) / 2)
      (ψ := fun T => √(κ₀ * κ₁) * ((r T * √(κ₁ / κ₀) * m t T +
        (r T * √(κ₁ / κ₀))⁻¹ * m 0 T) / 2)) fun T hT => by
        rw [hM1 T hT, hM0 T hT]
        rw [mul_inv]
        linear_combination (-(r T * m t T) * hs1 - (r T)⁻¹ * m 0 T * hs2) / 2, paths_smul]
  exact mul_le_mul_of_nonneg_left hmain (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot
