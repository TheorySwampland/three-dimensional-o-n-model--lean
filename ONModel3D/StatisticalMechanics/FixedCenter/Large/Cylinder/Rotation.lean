module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Column
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The pressure increase of a free column under an imaginary rotation
between two marked layers, center-plane/tilt-cost.md, lines 38–60. The bound
is uniform in the fields on the marked layers and in both extensions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open LayerChain (face)
open scoped ComplexConjugate InnerProductSpace

variable {N : ℕ+} {i j : Fin N}


section Section

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq B] {u v : E → B}
  {β a t s : ℝ} {p r m n q : ℕ}

private def half (u v : E → B) (β : ℝ) : C(B → Spin N, ℝ) :=
  ⟨fun x => Real.exp (β / 2 * lateral u v x),
    (continuous_const.mul (continuous_lateral u v)).rexp⟩

/-- Integration of the column layer by layer. -/
theorem integral_column (h : ℕ) (β a : ℝ) (p r m n : ℕ) (t s : ℝ) :
    ∫ σ, Complex.exp (twist (source u h) (sink v h) (active h β p r) i j (rotation h a m n) σ) *
      (Real.exp (energy u v h β p r m n i t s σ) : ℂ) ∂prior (Fin (h + 1) × B) N =
      ∫ x, tail (prior B N) (fun l => lift (layerWeight u v β i p r m n t s l))
        (rotatedLink i j β p r a m n) h 0 x ∂prior B N := by
  simp only [exp_energy]
  rw [integral_curry (fun x : Fin (h + 1) → B → Spin N =>
    (∏ k : Fin (h + 1), (layerWeight u v β i p r m n t s (0 + k) (x k) : ℂ)) *
      ∏ k : Fin h, rotatedLink i j β p r a m n (0 + k) (x k.castSucc, x k.succ))]
  exact integral_chain (prior B N) (fun l => lift (layerWeight u v β i p r m n t s l))
    (rotatedLink i j β p r a m n) h 0

omit [DecidableEq B] in
theorem rotatedLink_zero {l : ℕ} (hl : across a m (m + n) l = 0)
    (z : (B → Spin N) × (B → Spin N)) :
    rotatedLink i j β p r a m n l z = (linkWeight β p r l z : ℂ) := by
  change Complex.exp _ = ((Real.exp _ : ℝ) : ℂ)
  simp only [hl, vertical, edge_zero, Complex.ofReal_exp]
  push_cast
  rfl

theorem partition_column (h : ℕ) (β : ℝ) (p r m n : ℕ) (i : Fin N) (t s : ℝ) :
    partition (energy u v h β p r m n i t s) =
      ∫ x, tail (prior B N) (layerWeight u v β i p r m n t s) (linkWeight β p r) h 0 x
        ∂prior B N := by
  have h1 := integral_column (u := u) (v := v) (i := i) (j := i) h β 0 p r m n t s
  have hz (l : ℕ) : across (0 : ℝ) m (m + n) l = 0 := by simp [across]
  have h2 (σ : Fin (h + 1) × B → Spin N) :
      twist (source u h) (sink v h) (active h β p r) i i (rotation h 0 m n) σ = 0 := by
    have h3 : rotation (B := B) (E := E) h 0 m n = fun _ => 0 := by
      funext e
      rcases e with e | e
      · rfl
      · exact hz _
    simp [twist, h3]
  simp only [h2, Complex.exp_zero, one_mul] at h1
  rw [integral_complex_ofReal, integral_congr_ae (Eventually.of_forall fun x => tail_ofReal
    (φ := layerWeight u v β i p r m n t s) (G := linkWeight β p r) 0 (fun _ _ => rfl)
    (fun l _ z => rotatedLink_zero (hz l) z) h 0 le_rfl x), integral_complex_ofReal] at h1
  exact_mod_cast h1

theorem ratio_column (h : ℕ) :
    ratio (source u h) (sink v h) (active h β p r) i j (energy u v h β p r m n i t s)
      (rotation h a m n) ≤
        ‖∫ x, tail (prior B N) (fun l => lift (layerWeight u v β i p r m n t s l))
          (rotatedLink i j β p r a m n) h 0 x ∂prior B N‖ /
            partition (energy u v h β p r m n i t s) := by
  unfold ratio
  rw [integral_column]
  refine div_le_div_of_nonneg_right (Complex.re_le_norm _) ?_
  exact integral_nonneg fun _ => (Real.exp_pos _).le

theorem ratio_le (hij : i ≠ j) (hβ : 0 ≤ β) (h0 : 0 ≤ a) (ha : a ≤ 1) (hp : p ≤ m)
    (hr : m + (n + 2) ≤ r) {k J : ℕ} (hk : 0 < k) (hJ : J + 1 = k * (n + 1)) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hs : square (prior B N) (power (prior B N) (rotated i j u v β a) J) ≤
      Γ^(2 * (J + 1)) * square (prior B N) (power (prior B N) (step u v β) J)) :
    ratio (source u (m + (n + 2 + q))) (sink v (m + (n + 2 + q)))
      (active (m + (n + 2 + q)) β p r) i j (energy u v (m + (n + 2 + q)) β p r m (n + 2) i t s)
        (rotation (m + (n + 2 + q)) a m (n + 2)) ≤
      Real.exp (β * (8 * Fintype.card E + 10 * Fintype.card B)) * Γ^n := by
  let c := (Fintype.card E : ℝ) + Fintype.card B
  have hin (l : ℕ) (h1 : m ≤ l) (h2 : l < m + (n + 2)) : across β p r l = β :=
    ite_eq_left ⟨by omega, by omega⟩
  have hin' (l : ℕ) (h1 : m ≤ l) (h2 : l ≤ m + (n + 2)) : within β p r l = β :=
    ite_eq_left ⟨by omega, by omega⟩
  have hrot (l : ℕ) (h1 : m ≤ l) (h2 : l < m + (n + 2)) : across a m (m + (n + 2)) l = a :=
    ite_eq_left ⟨h1, h2⟩
  let w : C(B → Spin N, ℝ) := ⟨fun x => Real.exp (t * height i x),
    (continuous_const.mul (continuous_height i)).rexp⟩
  have hhalf (x : B → Spin N) : half u v β x * half u v β x = Real.exp (β * lateral u v x) := by
    change Real.exp _ * Real.exp _ = _
    rw [← Real.exp_add]
    congr 1
    ring
  have hmain := chain_le (ρ := prior B N) (φ := layerWeight u v β i p r m (n + 2) t s)
    (G := linkWeight β p r) (φ' := fun l => lift (layerWeight u v β i p r m (n + 2) t s l))
    (G' := rotatedLink i j β p r a m (n + 2)) (b := half u v β) (w := w)
    (K := step u v β) (L := rotated i j u v β a) (c₀ := Real.exp (-(β * c)))
    (c₁ := Real.exp (β * c)) (c₂ := Real.exp (β * (Fintype.card E + 2 * Fintype.card B)))
    (fun _ _ => Real.exp_pos _) (fun _ _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    (fun _ => (Real.exp_pos _).le) (fun _ _ => rfl) m n q
    (fun l hl => rotatedLink_zero (ite_eq_right fun h => by omega))
    (fun l hl => rotatedLink_zero (ite_eq_right fun h => by omega))
    (fun l h1 h2 x y => ?_) (fun l h1 h2 x y => ?_) (fun l h1 h2 => ?_) ?_
    (hermitian_step u v β) (Real.exp_pos _) (fun z => (step_bounds u v hβ z).1)
    (fun z => (step_bounds u v hβ z).2) (hermitian_rotated i j u v β a)
    (fun z => norm_rotated_le i j u v hij hβ h0 ha z) hk hJ hΓ hs
  · refine (ratio_column _).trans ?_
    rw [partition_column]
    refine div_le_of_le_mul₀ ?_ (mul_nonneg (Real.exp_pos _).le (pow_nonneg hΓ _))
      (hmain.trans_eq ?_)
    · exact integral_nonneg fun x => (tail_pos (fun _ _ => Real.exp_pos _)
        (fun _ _ => Real.exp_pos _) _ _ x).le
    · congr 2
      rw [← Real.exp_sub, ← Real.exp_sub, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      unfold c
      push_cast
      ring
  · change Real.exp _ * Real.exp _ * Real.exp _ = Real.exp _
    rw [← Real.exp_add, ← Real.exp_add, hin l h1 h2]
    congr 1
    ring
  · change ((Real.exp _ : ℝ) : ℂ) * Complex.exp _ * ((Real.exp _ : ℝ) : ℂ) = Complex.exp _
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
      hin l h1 h2, hrot l h1 h2]
    congr 1
    push_cast
    ring
  · ext x
    change Real.exp (within β p r l * lateral u v x + ((if l = m then t else 0) +
      if l = m + (n + 2) then s else 0) * height i x) = half u v β x * half u v β x
    rw [hhalf, hin' l h1.le h2.le, ite_eq_right (by omega : l ≠ m),
      ite_eq_right (by omega : l ≠ m + (n + 2)), add_zero, zero_mul, add_zero]
  · ext x
    change Real.exp (within β p r m * lateral u v x + ((if m = m then t else 0) +
      if m = m + (n + 2) then s else 0) * height i x) =
        Real.exp (t * height i x) * (half u v β x * half u v β x)
    rw [hhalf, hin' m le_rfl (by omega), ite_eq_left rfl,
      ite_eq_right (by omega : m ≠ m + (n + 2)), add_zero, ← Real.exp_add, add_comm]

end Section

/-- The pressure increase of the ordinary free column. -/
theorem gain_face (hij : i ≠ j) {β : ℝ} (hβ : 0 ≤ β) {a : ℝ} (h0 : 0 < a) (ha : a ≤ 1)
    (k : Fin 3) (L : ℕ) {M : ℕ} [NeZero M] (hM : 2 * L + 1 ∣ M) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : ∀ᶠ n : ℕ in atTop, prismGain β i j (n + 1) M a ≤ g) {p r m n q : ℕ} (hp : p ≤ m)
    (hr : m + (n + 2) ≤ r) (t s : ℝ) :
    let u := left (k := k) (L := L)
    let v := right (k := k) (L := L)
    let h := m + (n + 2 + q)
    ratio (source u h) (sink v h) (active h β p r) i j (energy u v h β p r m (n + 2) i t s)
      (rotation h a m (n + 2)) ≤
        Real.exp (26 * β * (2 * L + 1)^2 + (n + 2 : ℕ) * ((2 * L + 1)^2 * (a^2 / 2 * g) +
          β * (2 * (2 * L + 1)))) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hg
  let k₀ := n₀ + 1
  obtain ⟨J, hJ⟩ : ∃ J, J + 1 = k₀ * (n + 1) :=
    ⟨k₀ * (n + 1) - 1, Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
  have hJn : n₀ ≤ 2 * J + 1 := by
    have : k₀ ≤ k₀ * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [← hJ] at this
    omega
  let e := (2 * L + 1 : ℝ)^2 * (a^2 / 2 * g) + β * (2 * (2 * L + 1))
  have he : 0 ≤ e := by positivity
  have hs := trace_face (N := N) (k := k) hij hβ h0.ne' hM J (hn₀ _ hJn)
  have hs' : Real.exp ((2 * J + 2) * e) = Real.exp e^(2 * (J + 1)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hs'] at hs
  refine (ratio_le (q := q) (t := t) (s := s) hij hβ h0.le ha hp hr (Nat.succ_pos n₀) hJ
    (Real.exp_pos e).le hs).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  have hc : (Fintype.card (Plate k L) : ℝ) = (2 * L + 1)^2 := by exact_mod_cast card_plate k L
  have hb := bond_le k L
  rw [hc] at hb
  have h1 : β * (8 * Fintype.card (Bond k L) + 10 * Fintype.card (Plate k L)) ≤
      26 * β * (2 * L + 1)^2 := by
    rw [hc]
    have := mul_le_mul_of_nonneg_left hb hβ
    linarith only [this]
  have h2 : (n : ℝ) * e ≤ ((n + 2 : ℕ) : ℝ) * e :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith only) he
  exact add_le_add h1 h2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
