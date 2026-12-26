module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Size
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Rotation
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Spend

/-! The column descent of Stiffness.Predict.Descent with anisotropic
slots. Only the final direction of a column is allowed a complex phase.
All earlier directions annihilate the residual by an orthogonal rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor

open Finset Function Large.Wick
open Stiffness.Predict (dot read lifted lift avg rms state Bessel Fits coordinate)
open scoped ComplexConjugate

variable {τ κ Ω : Type*} [Fintype κ]

open Stiffness.Predict (axes bessel_axes exists_step)

variable [Fintype τ] [DecidableEq τ] [DecidableEq κ] [Nonempty κ]
  [Fintype Ω] [Nonempty Ω]

/-- The error is cubic in the largest column, with an exponential
factor that stays bounded when all columns are subdivided. -/
theorem exists_descent (ζ : Ω → τ → κ → ℝ)
    (Λ ρ : (Ω → Finset (τ ⊕ τ) → ℂ) →ₗ[ℝ] ℝ) {c K A : ℝ}
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hΛ : ∀ p B, (∀ σ T, ‖p σ T‖ ≤ B) → |Λ p| ≤ c * B)
    (hρ : ∀ p B, (∀ σ T, ‖p σ T‖ ≤ B) → |ρ p| ≤ c * B)
    (hζ : ∀ σ a k, |ζ σ a k| ≤ 1) (hζ₂ : Independent ζ) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ (q : τ → τ → ℝ) (E : ℝ), 0 ≤ E →
      (∀ (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ), Fits ζ q K D (fun _ _ => 0) →
        Λ (state ζ β D fun _ _ _ => 0) ≤ A * ρ (state ζ β D fun _ _ _ => 0) ^ 2 +
          E * Large.Wick.gauge (coordinate β)) →
      ∀ (Y : ℝ), 0 ≤ Y → Y ≤ 1 → ∀ (L : List (Column τ κ)),
        (∀ y ∈ L, ∀ a, y.radius a * (Fintype.card κ + 1) ≤ Y) →
        ∀ (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ), Fits ζ q K D (price L) →
          Λ (state ζ β D (cross ζ L)) ≤ A * ρ (state ζ β D (cross ζ L)) ^ 2 +
            Real.exp ((L.length * Fintype.card κ : ℕ) *
              ((Fintype.card ((τ × κ) ⊕ (τ × κ)) * Y) ^ 2 / 2)) *
                (E + (L.length * Fintype.card κ : ℕ) * (d * Y ^ 3)) *
                  Large.Wick.gauge (coordinate β) := by
  classical
  obtain ⟨d, hd, H⟩ := Stiffness.Predict.exists_step (ζ := ζ)
    Λ ρ hc (ceiling_nonneg κ hK) hA hΛ hρ hζ
  refine ⟨d, hd, ?_⟩
  intro q E hE hend Y hY hY₁ L
  let h := ((Fintype.card ((τ × κ) ⊕ (τ × κ)) : ℝ) * Y) ^ 2 / 2
  let G (n : ℕ) : ℝ := Real.exp (n * h) * (E + n * (d * Y ^ 3))
  have hG (n : ℕ) : 0 ≤ G n := by unfold G; positivity
  have hGs (n : ℕ) : Real.exp h * G n + d * Y ^ 3 ≤ G (n+1) := by
    have hh : 0 ≤ h := by unfold h; positivity
    have h₁ : 1 ≤ Real.exp (((n + 1 : ℕ) : ℝ) * h) := Real.one_le_exp (by positivity)
    have h₂ : G (n + 1) = Real.exp h * G n +
        Real.exp (((n + 1 : ℕ) : ℝ) * h) * (d * Y ^ 3) := by
      simp only [G, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add]
      ring
    rw [h₂]
    exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) h₁)
  change (∀ y ∈ L, ∀ a, y.radius a * (Fintype.card κ + 1) ≤ Y) →
    ∀ β D, Fits ζ q K D (price L) → Λ (state ζ β D (cross ζ L)) ≤
      A * ρ (state ζ β D (cross ζ L)) ^ 2 +
        G (L.length * Fintype.card κ) * Large.Wick.gauge (coordinate β)
  induction L with
  | nil =>
    intro _ β D hF
    rw [cross_nil]
    refine (hend β D hF).trans_eq ?_
    simp [G]
  | cons y L ih =>
    intro hL
    have hy := hL y List.mem_cons_self
    have ih' := ih fun z hz => hL z (List.mem_cons_of_mem _ hz)
    have hv {f : κ → ℝ} (hf : ∑ k, f k ^ 2 ≤ 1) (a : τ) (k : κ) :
        |y.image f a k| ≤ Y :=
      (y.entry_le hf a k).trans (le_trans
        (le_mul_of_one_le_right (y.nonneg a) (by simp)) (hy a))
    have hx {f : κ → ℝ} (hf : ∑ k, f k ^ 2 ≤ 1) (σ : Ω) (a : τ) :
        |read (ζ σ) (y.image f) a| ≤ Y :=
      (y.abs_read (hζ σ) hf a).trans ((mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right zero_le_one) (y.nonneg a)).trans (hy a))
    have hsymm (F : List (κ → ℝ)) (σ : Ω) (a b : τ) :
        cross ζ L σ a b + piece ζ y F σ a b = cross ζ L σ b a + piece ζ y F σ b a := by
      rw [cross_comm L σ a b, piece_comm y F σ a b]
    have key : ∀ (n : ℕ) (F : List (κ → ℝ)), F.length = n → n ≤ Fintype.card κ → Bessel F →
        ∀ β D, Fits ζ q K D
          (fun a b => price L a b + if F = [] then 0 else y.radius a * y.radius b) →
          Λ (state ζ β D fun σ a b => cross ζ L σ a b + piece ζ y F σ a b) ≤
            A * ρ (state ζ β D fun σ a b => cross ζ L σ a b + piece ζ y F σ a b) ^ 2 +
              G (L.length * Fintype.card κ + n) * Large.Wick.gauge (coordinate β) := by
      intro n
      induction n with
      | zero =>
        intro F hF₀ _ _ β D hF
        obtain rfl := List.length_eq_zero_iff.mp hF₀
        simpa [piece] using ih' β D (hF.mono fun a b => by simp)
      | succ n ihn =>
        intro F hFn hn hFB β D hF
        obtain ⟨f, F, rfl⟩ := List.exists_cons_of_ne_nil fun h : F = [] => by simp [h] at hFn
        have hFn' : F.length = n := by simpa using hFn
        have hF' : Fits ζ q K D (fun a b => price L a b + y.radius a * y.radius b) := by
          simpa using hF
        have hsize := bounds hζ hK hFB (hFn.le.trans hn) hF'
        let p := state ζ β D fun σ a b => cross ζ L σ a b + piece ζ y (f :: F) σ a b
        have finish (hs : Λ p ≤ A * ρ p ^ 2 + (Real.exp h * G (L.length * Fintype.card κ + n) +
            d * Y ^ 3) * Large.Wick.gauge (coordinate β)) :
            Λ p ≤ A * ρ p ^ 2 + G (L.length * Fintype.card κ + (n + 1)) *
              Large.Wick.gauge (coordinate β) :=
          hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hGs _) (gauge_nonneg _)))
        have hn' := (Nat.le_succ _).trans hn
        rcases F with _ | ⟨g, F⟩
        · obtain ⟨e, he, h₀⟩ := phase ρ p (fun σ => read (ζ σ) (y.image f))
          refine finish (H β D _ (fun σ a b => cross ζ L σ a b + piece ζ y [] σ a b)
            (y.image f) e Y _ hF.symm (hsymm []) (fun σ a b => ?_)
            (fun σ a b => (hsize σ a b).1) (fun σ a b => (hsize σ a b).2) hY hY₁
            (hv hFB.head) (hx hFB.head) he (hG _) h₀ fun g _ => ?_)
          · rw [piece_cons, add_assoc]
          · refine ihn [] hFn' hn' (fun x => by simpa using sum_nonneg fun k _ => sq_nonneg (x k))
              _ _ ?_
            exact (spend hF' hζ₂ hFB.head he).mono fun a b => by simp
        · obtain ⟨c, s, hcs, h₀⟩ := rotation ρ p ζ y f g
          have hR := hFB.rotate hcs
          let f' : κ → ℝ := fun k => c*f k + s*g k
          let g' : κ → ℝ := fun k => -s*f k + c*g k
          refine finish (H β D _ (fun σ a b => cross ζ L σ a b + piece ζ y (g' :: F) σ a b)
            (y.image f') 1 Y _ hF.symm (hsymm _) (fun σ a b => ?_)
            (fun σ a b => (hsize σ a b).1) (fun σ a b => (hsize σ a b).2) hY hY₁
            (hv hR.head) (hx hR.head) norm_one (hG _) h₀ fun t _ => ?_)
          · rw [piece_rotate ζ y f g F hcs, add_assoc]
          · have ht := ihn (g' :: F) (by simpa using hFn') hn' hR.tail
              (fun a k => β a k + t * (1 * (y.image f' a k : ℂ))) D (by simpa using hF)
            simpa only [one_pow, sub_self, zero_mul, add_zero] using ht
    intro β D hF
    have hax : (axes κ).length = Fintype.card κ := by simp [axes]
    have h₁ := key _ (axes κ) hax le_rfl bessel_axes β D (hF.mono fun a b => by
      rw [price_cons]
      split
      · exact add_le_add le_rfl (mul_nonneg (y.nonneg a) (y.nonneg b))
      · exact le_rfl)
    rw [← cross_cons] at h₁
    rwa [List.length_cons, Nat.succ_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor
end
