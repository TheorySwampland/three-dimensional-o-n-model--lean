module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Gain
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Orthogonal

/-! One column on one finite quotient. The third colour adds a share of the
curvature of the orthogonal plane, which is the curvature of the plane of the
field up to the magnetization, and the total is bounded by the pressure
increase, uniform-phase-diagram/ordering/deficit.md, equations (5) and (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory Filter PhaseDiagram
open LeeYang (mean)
open FixedCenter.Large (prismGain curvature)
open FixedCenter.Large.Cylinder (Plate Bond)
open Slab (act)

variable {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {L n : ℕ} {N : ℕ+}
  {i j k : Fin N} {β h r m g : ℝ}


/-- The time coordinate inside the column. -/
def elevation (hp : Set.InjOn p (box (n + L + 1) : Set Site)) (x : T) : ℝ :=
  Sum.elim (fun c : Cell L n => (c.1.val : ℝ)) (fun _ => 0) ((split hp).symm x)

omit [Fintype T] in
theorem elevation_inl (hp : Set.InjOn p (box (n + L + 1) : Set Site)) (c : Cell L n) :
    elevation hp (split hp (.inl c)) = c.1.val := by
  rw [elevation, Equiv.symm_apply_apply, Sum.elim_inl]

/-- The table is a gradient away from the surface. -/
theorem ribbon_eq (hp : Set.InjOn p (box (n + L + 1) : Set Site)) (f : T × Fin 3)
    (hf : f ∉ rim hp) : ribbon p L n f =
      elevation hp (FixedCenter.Large.target p f) - elevation hp f.1 := by
  classical
  have hι := isInside_split hp
  by_cases h1 : f ∈ Set.range (bondMap (L := L) (n := n) p)
  · obtain ⟨b, rfl⟩ := h1
    rw [hι.source, hι.target, elevation_inl, elevation_inl]
    cases b with
    | inl b =>
      have h2 : bondMap p (.inl b) ∉ ribbonSet p L n := fun hb => by
        obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hb
        exact Sum.inr_ne_inl (hι.inj (a₁ := .inr c) (a₂ := .inl b) hc)
      rw [ribbon, ite_eq_right h2]
      exact (sub_self _).symm
    | inr b =>
      have h2 : bondMap p (.inr b) ∈ ribbonSet p L n :=
        Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
      rw [ribbon, ite_eq_left h2]
      change (1:ℝ) = ((b.1.val + 1 : ℕ) : ℝ) - (b.1.val : ℕ)
      push_cast
      ring
  · have h2 : f ∉ ribbonSet p L n := fun hb => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hb
      exact h1 ⟨.inr b, rfl⟩
    have h3 : ¬(0 < inner (split hp) f.1 ∨ 0 < inner (split hp) (FixedCenter.Large.target p f)) :=
      fun h => hf (mem_leaving.mpr ⟨h1, h⟩)
    have h4 (x : T) (hx : ¬0 < inner (split hp) x) : elevation hp x = 0 := by
      obtain ⟨y, rfl⟩ := (split hp).surjective x
      cases y with
      | inl c => exact absurd (by rw [inner_inl]; exact one_pos) hx
      | inr c => rw [elevation, Equiv.symm_apply_apply, Sum.elim_inr]
    rw [ribbon, ite_eq_right h2, h4 _ fun h => h3 (.inl h), h4 _ fun h => h3 (.inr h), sub_zero]

/-- The inequality on one quotient with the curvature of the plane of the field. -/
theorem finite_step (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hβ : 0 ≤ β) (hh : 0 ≤ h) (hr : 0 < r) (hr1 : r ≤ 1) (hn : 0 < n) (hm : 0 ≤ m)
    (hp : Set.InjOn p (box (n + L + 1) : Set Site))
    (hmx : ∀ x, mean (act (N := N) i Prod.fst (FixedCenter.Large.target p) (fun _ => β) fun _ => h)
      (fun σ => (σ x).val i) ≤ m)
    {M : ℕ} [NeZero M] (hM : 2 * L + 1 ∣ M)
    (hg : ∀ᶠ m : ℕ in atTop, prismGain β i j (m + 1) M r ≤ g) {V : ℝ}
    (hV : V = n * (2 * L + 1)^2) :
    r^2 / 2 * ((1 + Spectator.rate V) * curvature Prod.fst (FixedCenter.Large.target p) (fun _ => β)
        i j (act (N := N) i Prod.fst (FixedCenter.Large.target p) (fun _ => β) fun _ => h)
          (ribbon p L n) - m * (β * V + 4 * (β * V)^2)) -
      6 * Real.exp (2 * β) * (r^2 * V / (2 + Real.log V)^2) ≤
        V * (r^2 / 2 * g) + (β * (28 * (2 * L + 1)^2 + 22 * (n + 1) * (2 * L + 1)) +
          2 * h * (n + 1) * (2 * L + 1)^2) := by
  classical
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl1 : (1:ℝ) ≤ (2 * L + 1)^2 := one_le_pow₀ (by linarith only [(Nat.cast_nonneg L : (0:ℝ) ≤ L)])
  have hV1 : 1 ≤ V := by
    rw [hV]
    exact one_le_mul_of_one_le_of_one_le hn1 hl1
  have hs (f : T × Fin 3) : 0 ≤ ribbon p L n f ∧ ribbon p L n f ≤ 1 := by
    unfold ribbon
    split_ifs <;> norm_num
  have hS : ((ribbonSet p L n).card : ℝ) ≤ V := by
    rw [hV]
    exact card_ribbonSet_le
  have h5 := Spectator.spectator_gain_log (N := N) (u := Prod.fst) (v := FixedCenter.Large.target p)
    (J := fun _ => β) (h := fun _ => h) (α := ribbon p L n) hij hik hjk (fun _ => hβ) (fun _ => hh)
    (S := ribbonSet p L n) (D := rim hp) (φ := elevation hp)
    (fun f hf => by rw [ribbon, ite_eq_right hf])
    (fun f => abs_le.mpr ⟨by linarith only [(hs f).1], (hs f).2⟩) (ribbon_eq hp) hβ
    (fun _ _ => le_rfl) hV1 hS hr.le hr1
  have h6 := window_gain_le (N := N) (g := g) h3 h4 hij hβ hh hr.ne' hp hM hg
  have h7 := curvature_le_orthogonal (N := N) (u := Prod.fst) (v := FixedCenter.Large.target p)
    (J := fun _ => β) (h := fun _ => h) hij hik hjk (fun _ => hβ) (fun _ => hh) hmx (ribbon p L n)
  have hsum : ∑ f, ribbon p L n f ≤ V := by
    refine le_trans (le_of_eq ?_) hS
    simp only [ribbon, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum0 : 0 ≤ ∑ f, ribbon p L n f := Finset.sum_nonneg fun f _ => (hs f).1
  have h8 : ∑ f, β * ribbon p L n f ^ 2 ≤ β * V := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun f _ => ?_).trans hsum) hβ
    rw [sq]
    exact mul_le_of_le_one_right (hs f).1 (hs f).2
  have h9 : ∑ f, β * |ribbon p L n f| ≤ β * V := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun f _ => ?_).trans hsum) hβ
    rw [abs_of_nonneg (hs f).1]
  have h10 : 0 ≤ ∑ f, β * |ribbon p L n f| :=
    Finset.sum_nonneg fun f _ => mul_nonneg hβ (abs_nonneg _)
  have h11 := h7.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add h8
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h10 h9 2) zero_le_four)) hm) _)
  obtain ⟨hρ, hρ1⟩ := Spectator.rate_bounds hV1
  have h12 := h5.trans h6
  rw [energy_eq_act, ← hV] at h12
  refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _) h12
  let κ := curvature Prod.fst (FixedCenter.Large.target p) (fun _ => β) i j
    (act (N := N) i Prod.fst (FixedCenter.Large.target p) (fun _ => β) fun _ => h) (ribbon p L n)
  let E := m * (β * V + 4 * (β * V)^2)
  have hE : 0 ≤ E := by positivity
  have h13 := mul_le_mul_of_nonneg_left h11 hρ.le
  have h14 : Spectator.rate V * E ≤ E := mul_le_of_le_one_left hE (hρ1.trans (by norm_num))
  change (1 + Spectator.rate V) * κ - E ≤ κ + _
  change Spectator.rate V * κ ≤ Spectator.rate V * (_ + E) at h13
  linarith only [h13, h14]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
