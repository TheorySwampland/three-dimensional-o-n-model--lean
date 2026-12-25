module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Part
import Mathlib.Tactic

/-! Descent along the parts of a vector covariance, dimer-hit/color-wick.md, lines
81–134, with the phase of continuity/real-wick.md, lines 21–35. In every part
all directions but one are taken real and orthogonal to the prescribed change,
so the edge weight which is left has rank one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open Finset Function FixedCenter.Large.Wick
open scoped ComplexConjugate

variable {τ κ Ω : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Nonempty Ω]

/-- The estimate for all lists of parts from the estimate without cross weight. A relation
`V` between the means and the edge weights which survives every step in the directions
allowed by `W` may be assumed in the estimate without cross weight. -/
theorem exists_descent_of (V : (τ → κ → ℂ) → (τ → τ → κ → κ → ℂ) → Prop) (W : (τ → ℝ) → Prop)
    (hV : ∀ y, W y → ∀ (f : κ → ℝ) (g : ℝ) (e : ℂ) β D, V β D →
      V (fun a k => β a k + g * (e * ((y a * f k : ℝ) : ℂ))) fun a b k l => D a b k l +
        (1 - e ^ 2) * (((y a * f k : ℝ) : ℂ) * ((y b * f l : ℝ) : ℂ)))
    (ζ : Ω → τ → κ → ℝ) (Λ ρ : (Ω → Finset (τ ⊕ τ) → ℂ) →ₗ[ℝ] ℝ) {c K A : ℝ}
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hΛ : ∀ p B, (∀ σ T, ‖p σ T‖ ≤ B) → |Λ p| ≤ c * B)
    (hρ : ∀ p B, (∀ σ T, ‖p σ T‖ ≤ B) → |ρ p| ≤ c * B) (hζ : ∀ σ a k, |ζ σ a k| ≤ 1)
    (hζ2 : ∀ a b, a ≠ b → ∀ f : κ → ℝ, ∑ k, f k ^ 2 ≤ 1 →
      avg (fun σ => dot f (ζ σ a) ^ 2 * dot f (ζ σ b) ^ 2) ≤ 1) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ (q : τ → τ → ℝ) (E : ℝ), 0 ≤ E →
      (∀ (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ), V β D → Fits ζ q K D (fun _ _ => 0) →
        Λ (state ζ β D fun _ _ _ => 0) ≤ A * ρ (state ζ β D fun _ _ _ => 0) ^ 2 +
          E * FixedCenter.Large.Wick.gauge (coordinate β)) →
      ∀ (Y : ℝ), 0 ≤ Y → Y ≤ 1 → ∀ (L : List (τ → ℝ)), (∀ y ∈ L, ∀ a, 0 ≤ y a) →
        (∀ y ∈ L, ∀ a, y a * (Fintype.card κ + 1) ≤ Y) → (∀ y ∈ L, W y) →
        ∀ (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ), V β D → Fits ζ q K D (blend L) →
          Λ (state ζ β D (cross ζ L)) ≤ A * ρ (state ζ β D (cross ζ L)) ^ 2 +
            Real.exp ((L.length * Fintype.card κ : ℕ) *
              ((Fintype.card ((τ × κ) ⊕ (τ × κ)) * Y) ^ 2 / 2)) *
                (E + (L.length * Fintype.card κ : ℕ) * (d * Y ^ 3)) *
                  FixedCenter.Large.Wick.gauge (coordinate β) := by
  set n₀ : ℝ := ((Fintype.card κ : ℕ) : ℝ) with hn₀
  have hn0 : 0 ≤ n₀ := Nat.cast_nonneg _
  obtain ⟨d, hd, H⟩ := exists_step (ζ := ζ) (K := 2 * (n₀ + 1) ^ 2 * K) Λ ρ hc (by positivity) hA
    hΛ hρ hζ
  refine ⟨d, hd, ?_⟩
  intro q E hE hend Y hY hY1 L
  set h := ((Fintype.card ((τ × κ) ⊕ (τ × κ)) : ℝ) * Y) ^ 2 / 2 with hh
  have hh0 : 0 ≤ h := by positivity
  let G (n : ℕ) : ℝ := Real.exp (n * h) * (E + n * (d * Y ^ 3))
  have hG (n : ℕ) : 0 ≤ G n := by positivity
  have hGs (n : ℕ) : Real.exp h * G n + d * Y ^ 3 ≤ G (n + 1) := by
    have e1 : Real.exp (((n + 1 : ℕ) : ℝ) * h) = Real.exp h * Real.exp (n * h) := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
    have e2 : 1 ≤ Real.exp (((n + 1 : ℕ) : ℝ) * h) := Real.one_le_exp (by positivity)
    have e4 : d * Y ^ 3 ≤ Real.exp (((n + 1 : ℕ) : ℝ) * h) * (d * Y ^ 3) :=
      le_mul_of_one_le_left (by positivity) e2
    have e5 : G (n + 1) = Real.exp h * G n +
        Real.exp (((n + 1 : ℕ) : ℝ) * h) * (d * Y ^ 3) := by
      simp only [G]
      rw [e1]
      push_cast
      ring
    rw [e5]
    linarith
  change (∀ y ∈ L, ∀ a, 0 ≤ y a) → (∀ y ∈ L, ∀ a, y a * (n₀ + 1) ≤ Y) → (∀ y ∈ L, W y) →
    ∀ β D, V β D → Fits ζ q K D (blend L) → Λ (state ζ β D (cross ζ L)) ≤
      A * ρ (state ζ β D (cross ζ L)) ^ 2 + G (L.length * Fintype.card κ) * _
  induction L with
  | nil =>
    intro _ _ _ β D hVD hF
    have e : cross ζ ([] : List (τ → ℝ)) = fun _ _ _ => 0 := by
      funext σ a b
      simp [cross, blend]
    rw [e]
    refine (hend β D hVD hF).trans_eq ?_
    simp [G]
  | cons y L ih =>
    intro hL0 hLY hLW
    have hyW := hLW y List.mem_cons_self
    have hy0 := hL0 y List.mem_cons_self
    have hyY := hLY y List.mem_cons_self
    have hL0' : ∀ z ∈ L, ∀ a, 0 ≤ z a := fun z hz => hL0 z (List.mem_cons_of_mem _ hz)
    have ih' := ih hL0' fun z hz => hLY z (List.mem_cons_of_mem _ hz)
    replace ih' := ih' fun z hz => hLW z (List.mem_cons_of_mem _ hz)
    have hblend := blend_nonneg hL0'
    have hyn (a : τ) : y a * n₀ ≤ Y := by nlinarith [hyY a, hy0 a]
    have hy1 (a : τ) : y a ≤ Y := by nlinarith [hyY a, hy0 a]
    have key : ∀ (n : ℕ) (F : List (κ → ℝ)), F.length = n → Bessel F →
        ∀ β D, V β D → Fits ζ q K D (fun a b => blend L a b + if F = [] then 0 else y a * y b) →
          Λ (state ζ β D fun σ a b => cross ζ L σ a b + block ζ y F σ a b) ≤
            A * ρ (state ζ β D fun σ a b => cross ζ L σ a b + block ζ y F σ a b) ^ 2 +
              G (L.length * Fintype.card κ + n) * FixedCenter.Large.Wick.gauge (coordinate β) := by
      intro n
      induction n with
      | zero =>
        intro F hF0 _ β D hVD hF
        obtain rfl := List.length_eq_zero_iff.mp hF0
        have e : (fun σ a b => cross ζ L σ a b + block ζ y [] σ a b) = cross ζ L := by
          funext σ a b
          simp [block]
        rw [e]
        exact ih' β D hVD (hF.mono fun a b => by simp)
      | succ n ihn =>
        intro F hFn hFB β D hVD hF
        obtain ⟨f, F, rfl⟩ := List.exists_cons_of_ne_nil fun h : F = [] => by simp [h] at hFn
        have hFn' : F.length = n := by simpa using hFn
        have hF' : Fits ζ q K D fun a b => blend L a b + y a * y b := by simpa using hF
        -- Common bounds for a step in a direction of length at most one.
        have hcrossK (σ : Ω) (a b : τ) : |cross ζ L σ a b + block ζ y (f :: F) σ a b| ≤ n₀ * K := by
          have h1 : |cross ζ L σ a b| ≤ blend L a b * n₀ := by
            rw [cross, abs_mul, abs_of_nonneg (hblend a b)]
            exact mul_le_mul_of_nonneg_left (abs_dot_le (hζ σ a) (hζ σ b)) (hblend a b)
          have h2 := abs_block_le hy0 hζ hFB σ a b
          have h3 : 0 ≤ n₀ * (K - 2 * (blend L a b + y a * y b)) := by
            rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k⟩⟩
            · simp [hn₀]
            · exact mul_nonneg hn0 (by linarith [hF'.entry a b k k, norm_nonneg (D a b k k)])
          have h4 : 0 ≤ n₀ * (blend L a b + y a * y b) :=
            mul_nonneg hn0 (add_nonneg (hblend a b) (mul_nonneg (hy0 a) (hy0 b)))
          refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
          linarith
        have hK1 : n₀ * K ≤ 2 * (n₀ + 1) ^ 2 * K :=
          mul_le_mul_of_nonneg_right (by nlinarith) hK
        have hRK (σ : Ω) (a b : τ) : |cross ζ L σ a b + block ζ y (f :: F) σ a b| ≤
            2 * (n₀ + 1) ^ 2 * K := (hcrossK σ a b).trans hK1
        have hQK (σ : Ω) (a b : τ) : ‖((cross ζ L σ a b + block ζ y (f :: F) σ a b : ℝ) : ℂ) +
            lift (lifted (ζ σ)) D a b‖ ≤ 2 * (n₀ + 1) ^ 2 * K := by
          have h1 : ‖lift (lifted (ζ σ)) D a b‖ ≤ (n₀ * 1) ^ 2 * K :=
            norm_lift_le zero_le_one (fun a k => by
              rw [lifted, Complex.norm_real]
              exact hζ σ a k) fun k l => by
                have := hF'.entry a b k l
                linarith [hblend a b, mul_nonneg (hy0 a) (hy0 b)]
          refine (norm_add_le _ _).trans ((add_le_add ?_ h1).trans
            (?_ : n₀ * K + (n₀ * 1) ^ 2 * K ≤ _))
          · rw [Complex.norm_real]
            exact hcrossK σ a b
          · rw [← add_mul]
            exact mul_le_mul_of_nonneg_right (by nlinarith) hK
        have hv {g : κ → ℝ} (hg : ∑ k, g k ^ 2 ≤ 1) (a : τ) (k : κ) : |y a * g k| ≤ Y := by
          rw [abs_mul, abs_of_nonneg (hy0 a)]
          exact (mul_le_of_le_one_right (hy0 a) (abs_le_one_of_sum hg k)).trans (hy1 a)
        have hx {g : κ → ℝ} (hg : ∑ k, g k ^ 2 ≤ 1) (σ : Ω) (a : τ) :
            |read (ζ σ) (fun a k => y a * g k) a| ≤ Y := by
          rw [read_dot, abs_mul, abs_of_nonneg (hy0 a)]
          exact (mul_le_mul_of_nonneg_left (abs_dot_le (abs_le_one_of_sum hg) (hζ σ a))
            (hy0 a)).trans (hyn a)
        have hsymm (F : List (κ → ℝ)) (σ : Ω) (a b : τ) :
            cross ζ L σ a b + block ζ y F σ a b = cross ζ L σ b a + block ζ y F σ b a := by
          simp only [cross, block, blend_comm L a b, mul_comm (y a), mul_comm (ζ σ a _),
            mul_comm (dot _ (ζ σ a))]
        let p := state ζ β D fun σ a b => cross ζ L σ a b + block ζ y (f :: F) σ a b
        have hW : 0 ≤ FixedCenter.Large.Wick.gauge (coordinate β) := gauge_nonneg _
        have finish (hs : Λ p ≤ A * ρ p ^ 2 + (Real.exp h * G (L.length * Fintype.card κ + n) +
            d * Y ^ 3) * FixedCenter.Large.Wick.gauge (coordinate β)) :
            Λ p ≤ A * ρ p ^ 2 + G (L.length * Fintype.card κ + (n + 1)) *
              FixedCenter.Large.Wick.gauge (coordinate β) :=
          hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hGs _) hW))
        rcases F with _ | ⟨g, F⟩
        · -- The last direction carries a phase.
          have hf := hFB.head
          let x (σ : Ω) := read (ζ σ) fun a k => y a * f k
          obtain ⟨c, s, hcs, h0⟩ := exists_rotation (ρ fun σ => tilt (step 1 (x σ)) (p σ))
            (ρ fun σ => tilt (step Complex.I (x σ)) (p σ))
          let e : ℂ := ⟨c, s⟩
          have he : ‖e‖ = 1 := by
            have : ‖e‖ ^ 2 = 1 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
              linarith
            exact (pow_eq_one_iff_of_nonneg (norm_nonneg e) two_ne_zero).mp this
          refine finish (H β D _ (fun σ a b => cross ζ L σ a b + block ζ y [] σ a b)
            (fun a k => y a * f k) e Y _ hF.symm (hsymm []) (fun σ a b => ?_) hQK hRK hY hY1 (hv hf)
              (hx hf) he (hG _) ?_ fun g _ => ?_)
          · rw [read_dot, read_dot]
            simp only [block, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            ring
          · have e1 : (fun σ => tilt (step e (x σ)) (p σ)) =
                c • (fun σ => tilt (step 1 (x σ)) (p σ)) +
                  s • fun σ => tilt (step Complex.I (x σ)) (p σ) := by
              funext σ
              exact tilt_step e (x σ) (p σ)
            change ρ (fun σ => tilt (step e (x σ)) (p σ)) = 0
            rw [e1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            exact h0
          · refine ihn [] hFn' (fun x => by simpa using sum_nonneg fun k _ => sq_nonneg (x k)) _ _
              (hV y hyW f _ e β D hVD) ?_
            exact (hF'.spend (r' := blend L) hy0 hf hζ2 he fun a b => rfl).mono fun a b => by simp
        · -- Two directions leave a real direction without linear change.
          let x (f : κ → ℝ) (σ : Ω) := read (ζ σ) fun a k => y a * f k
          obtain ⟨c, s, hcs, h0⟩ := exists_rotation (ρ fun σ => tilt (step 1 (x f σ)) (p σ))
            (ρ fun σ => tilt (step 1 (x g σ)) (p σ))
          have hR := hFB.rotate hcs
          have hf := hR.head
          let f' : κ → ℝ := fun k => c * f k + s * g k
          let g' : κ → ℝ := fun k => -s * f k + c * g k
          refine finish (H β D _ (fun σ a b => cross ζ L σ a b + block ζ y (g' :: F) σ a b)
            (fun a k => y a * f' k) 1 Y _ hF.symm (hsymm _) (fun σ a b => ?_) hQK hRK hY hY1 (hv hf)
              (hx hf) norm_one (hG _) ?_ fun t _ => ?_)
          · rw [read_dot, read_dot]
            simp only [block, List.map_cons, List.sum_cons, f', g', dot_linear]
            linear_combination (-(y a * y b * (dot f (ζ σ a) * dot f (ζ σ b) +
              dot g (ζ σ a) * dot g (ζ σ b)))) * hcs
          · have e1 : (fun σ => tilt (step 1 (x f' σ)) (p σ)) =
                c • (fun σ => tilt (step 1 (x f σ)) (p σ)) +
                  s • fun σ => tilt (step 1 (x g σ)) (p σ) := by
              funext σ
              have e2 : x f' σ = fun a => c * x f σ a + s * x g σ a := by
                funext a
                simp only [x, read_dot, f', dot_linear]
                ring
              rw [e2]
              exact tilt_linear c s _ _ (p σ)
            change ρ (fun σ => tilt (step 1 (x f' σ)) (p σ)) = 0
            rw [e1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            exact h0
          · have e1 : (fun a b k l => D a b k l + (1 - (1:ℂ) ^ 2) *
                (((y a * f' k : ℝ) : ℂ) * ((y b * f' l : ℝ) : ℂ))) = D := by
              funext a b k l
              ring
            have := ihn (g' :: F) (by simpa using hFn') hR.tail
              (fun a k => β a k + t * (1 * ((y a * f' k : ℝ) : ℂ))) D
              (by simpa only [e1] using hV y hyW f' t 1 β D hVD) (by simpa using hF)
            dsimp only
            rw [e1]
            exact this
    intro β D hVD hF
    have hax : (axes κ).length = Fintype.card κ := by simp [axes]
    have h1 := key _ (axes κ) hax bessel_axes β D hVD (hF.mono fun a b => by
      split_ifs
      · simp only [blend, add_zero]
        exact le_add_of_nonneg_right (mul_nonneg (hy0 a) (hy0 b))
      · exact le_rfl)
    rw [← cross_cons] at h1
    have e : L.length * Fintype.card κ + Fintype.card κ = (y :: L).length * Fintype.card κ := by
      rw [List.length_cons, Nat.succ_mul]
    rwa [e] at h1

/-- The estimate for all lists of parts from the estimate without cross weight. -/
theorem exists_descent (ζ : Ω → τ → κ → ℝ) (Λ ρ : (Ω → Finset (τ ⊕ τ) → ℂ) →ₗ[ℝ] ℝ) {c K A : ℝ}
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hΛ : ∀ p B, (∀ σ T, ‖p σ T‖ ≤ B) → |Λ p| ≤ c * B)
    (hρ : ∀ p B, (∀ σ T, ‖p σ T‖ ≤ B) → |ρ p| ≤ c * B) (hζ : ∀ σ a k, |ζ σ a k| ≤ 1)
    (hζ2 : ∀ a b, a ≠ b → ∀ f : κ → ℝ, ∑ k, f k ^ 2 ≤ 1 →
      avg (fun σ => dot f (ζ σ a) ^ 2 * dot f (ζ σ b) ^ 2) ≤ 1) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ (q : τ → τ → ℝ) (E : ℝ), 0 ≤ E →
      (∀ (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ), Fits ζ q K D (fun _ _ => 0) →
        Λ (state ζ β D fun _ _ _ => 0) ≤ A * ρ (state ζ β D fun _ _ _ => 0) ^ 2 +
          E * FixedCenter.Large.Wick.gauge (coordinate β)) →
      ∀ (Y : ℝ), 0 ≤ Y → Y ≤ 1 → ∀ (L : List (τ → ℝ)), (∀ y ∈ L, ∀ a, 0 ≤ y a) →
        (∀ y ∈ L, ∀ a, y a * (Fintype.card κ + 1) ≤ Y) →
        ∀ (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ), Fits ζ q K D (blend L) →
          Λ (state ζ β D (cross ζ L)) ≤ A * ρ (state ζ β D (cross ζ L)) ^ 2 +
            Real.exp ((L.length * Fintype.card κ : ℕ) *
              ((Fintype.card ((τ × κ) ⊕ (τ × κ)) * Y) ^ 2 / 2)) *
                (E + (L.length * Fintype.card κ : ℕ) * (d * Y ^ 3)) *
                  FixedCenter.Large.Wick.gauge (coordinate β) := by
  obtain ⟨d, hd, H⟩ := exists_descent_of (fun _ _ => True) (fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) ζ Λ ρ hc hK hA hΛ hρ hζ hζ2
  exact ⟨d, hd, fun q E hE h Y hY hY1 L hL hLY β D =>
    H q E hE (fun β D _ => h β D) Y hY hY1 L hL hLY (fun _ _ => trivial) β D trivial⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
