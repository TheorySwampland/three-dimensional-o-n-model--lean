module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Pin
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Spun
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Leave
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Ribbon

/-! The rotated integral of a column inside a large quotient, with doubled
couplings on the bonds which leave the column. Fixing the outer spins to the
axis separates the column, and its rotated weight grows at most like the
pressure of the free section, up to the surface of the column,
uniform-phase-diagram/ordering/deficit.md, equation (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory Filter PhaseDiagram
open LeeYang hiding source energy continuous_energy
open FixedCenter.Large (prismGain)
open FixedCenter.Large.Plane (energy continuous_energy)
open FixedCenter.Large.Cylinder (left right Plate Bond)
open FixedCenter.Large.Charge (bondPotential)
open Spectator (spun doubled le_doubled)

variable {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {L n : ℕ} {N : ℕ+} {i j : Fin N}
  {β h r : ℝ}

/-- The bonds which leave the column. -/
def rim (hp : Set.InjOn p (box (n + L + 1) : Set Site)) : Finset (T × Fin 3) :=
  leaving (split hp) Prod.fst (FixedCenter.Large.target p) (bondMap (L := L) (n := n) p)

/-- The gain of the column with doubled couplings on its surface. -/
theorem window_gain_le (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (hr : r ≠ 0) (hp : Set.InjOn p (box (n + L + 1) : Set Site)) {M : ℕ} [NeZero M]
    (hM : 2 * L + 1 ∣ M) {g : ℝ} (hg : ∀ᶠ m : ℕ in atTop, prismGain β i j (m + 1) M r ≤ g) :
    Real.log (spun i j Prod.fst (FixedCenter.Large.target p) (doubled (rim hp) fun _ => β)
        (energy (N := N) i Prod.fst (FixedCenter.Large.target p) (doubled (rim hp) fun _ => β)
          (fun _ => h) 0) (fun e => r * ribbon p L n e) /
      partition (energy (N := N) i Prod.fst (FixedCenter.Large.target p) (fun _ => β)
        (fun _ => h) 0)) ≤
      n * (2 * L + 1)^2 * (r^2 / 2 * g) + (β * (28 * (2 * L + 1)^2 + 22 * (n + 1) * (2 * L + 1)) +
        2 * h * (n + 1) * (2 * L + 1)^2) := by
  classical
  let u : T × Fin 3 → T := Prod.fst
  let v := FixedCenter.Large.target p
  let J : T × Fin 3 → ℝ := doubled (rim hp) fun _ => β
  let ι := bondMap (L := L) (n := n) p
  let l : ℝ := 2 * L + 1
  have hl : 0 < l := by positivity
  have hι := isInside_split hp
  have hJ (f) : 0 ≤ J f := hβ.trans (le_doubled _ (fun _ => hβ) f)
  have hJ2 (f) : J f ≤ 2 * β := by
    simp only [J, doubled]
    split_ifs <;> linarith only [hβ]
  have hJι (b) : J (ι b) = β := by
    have h1 : ι b ∉ rim hp := fun hb => (mem_leaving.mp hb).1 ⟨b, rfl⟩
    simp only [J, doubled, ite_eq_right h1, mul_one]
  have hD := (card_leaving_le (e := split hp) (u := u) (v := v) (ι := ι)).trans (sum_load_split_le hp)
  have ha (f) (hf : f ∉ Set.range ι) : r * ribbon p L n f = 0 := by
    have h1 : f ∉ ribbonSet p L n := fun hb => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hb
      exact hf ⟨.inr b, rfl⟩
    rw [ribbon, ite_eq_right h1, mul_zero]
  have haι (b) : r * ribbon p L n (ι b) = steps (Bond 0 L) (Plate 0 L) n r b := by
    cases b with
    | inl b =>
      have h1 : ι (.inl b) ∉ ribbonSet p L n := fun hb => by
        obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hb
        exact Sum.inr_ne_inl (hι.inj (a₁ := .inr c) (a₂ := .inl b) hc)
      rw [ribbon, ite_eq_right h1, mul_zero]
      rfl
    | inr b =>
      have h1 : ι (.inr b) ∈ ribbonSet p L n := Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
      rw [ribbon, ite_eq_left h1, mul_one]
      rfl
  have hcard : (Fintype.card (Plate 0 L) : ℝ) = l^2 := by
    change _ = (2 * (L:ℝ) + 1)^2
    exact_mod_cast FixedCenter.Large.Cylinder.card_plate 0 L
  have hV (x : Plate 0 L → Spin N) : |bondPotential N β left right x| ≤ β * (2 * l^2) := by
    change |β * FixedCenter.Large.Cylinder.lateral left right x| ≤ _
    rw [abs_mul, abs_of_nonneg hβ, ← hcard]
    exact mul_le_mul_of_nonneg_left ((FixedCenter.Large.Cylinder.lateral_mem left right x).trans
      (FixedCenter.Large.Cylinder.bond_le 0 L)) hβ
  have hA : β * Fintype.card (Plate 0 L) ≤ β * (2 * l^2) := by
    rw [hcard]
    exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg l]) hβ
  have hq := log_stripLevel_le (N := N) hij hβ hr 0 L hM hg
  have h5 := pinnedMean_column_le (J := J) (h := fun _ => h) hij hβ hι hJ (fun _ => hh) hJι ha haι
    hV hA hq
  have h6 := (spun_le_pinned (N := N) (u := u) (v := v) h3 h4 hij hJ (fun _ => hh) (split hp)
    fun e => r * ribbon p L n e).trans (mul_le_mul_of_nonneg_right h5
      (LeeYang.partition_pos (continuous_energy (U := 0) continuous_const)).le)
  have h7 := h6.trans (mul_le_mul_of_nonneg_left (partition_doubled_le (N := N) (i := i) (u := u)
    (v := v) (h := fun _ => h) hβ (rim hp)) (Real.exp_pos _).le)
  have hZ : 0 < partition (energy (N := N) i u v (fun _ => β) (fun _ => h) 0) :=
    LeeYang.partition_pos (continuous_energy (U := 0) continuous_const)
  have hs : 0 < spun i j u v J (energy (N := N) i u v J (fun _ => h) 0)
      fun e => r * ribbon p L n e :=
    (LeeYang.partition_pos (continuous_energy (U := 0) continuous_const)).trans_le
      (partition_le_spun hij hJ (fun _ => hh) _)
  refine (Real.log_le_iff_le_exp (div_pos hs hZ)).mpr ((div_le_iff₀ hZ).mpr (h7.trans ?_))
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ.le
  have h8 : ∑ x, (load (split hp) u v J ι x + h) ≤
      2 * β * (2 * l^2 + 4 * (n + 1) * l) + h * ((n + 1) * l^2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [hcard]
    have h9 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      load_mono (e := split hp) (u := u) (v := v) (ι := ι) hJ2 x
    rw [← Finset.mul_sum] at h9
    have h10 := mul_le_mul_of_nonneg_left (sum_load_split_le hp) (by positivity : 0 ≤ 2 * β)
    linarith only [h9, h10]
  have h9 := mul_le_mul_of_nonneg_left hD hβ
  change 2 * ∑ x, (load (split hp) u v J ι x + h) + 9 * (β * (2 * l^2)) +
    n * (l^2 * (r^2 / 2 * g) + β * (2 * l)) + β * (rim hp).card ≤ n * l^2 * (r^2 / 2 * g) +
      (β * (28 * l^2 + 22 * (n + 1) * l) + 2 * h * (n + 1) * l^2)
  change β * ((rim hp).card : ℝ) ≤ β * (2 * l^2 + 4 * (n + 1) * l) at h9
  have h10 : 0 ≤ β * l := mul_nonneg hβ hl.le
  linarith only [h8, h9, h10]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
