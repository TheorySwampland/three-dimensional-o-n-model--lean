module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic.Ring

/-! Integrals over the layers of a finite column. An open chain reduces to a
backward recursion, and a closed chain to the Hilbert–Schmidt norm of a power,
center-plane/tilt-cost.md, lines 38–60 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter
open scoped ComplexConjugate

variable {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
  (ρ : Measure X) [IsProbabilityMeasure ρ]


omit [T2Space X] in
theorem integral_cons {n : ℕ} {F : (Fin (n + 1) → X) → 𝕜} (hF : Continuous F) :
    ∫ σ, F σ ∂Measure.pi (fun _ => ρ) =
      ∫ x, ∫ τ : Fin n → X, F (Fin.cons x τ) ∂Measure.pi (fun _ => ρ) ∂ρ := by
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ρ) 0).symm
  have hs (p : X × (Fin n → X)) :
      (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p = Fin.cons p.1 p.2 :=
    Fin.insertNth_zero' _ _
  rw [← hp.integral_comp' F]
  simp only [hs]
  have hc : Continuous fun p : X × (Fin n → X) => (Fin.cons p.1 p.2 : Fin (n + 1) → X) := by
    refine continuous_pi fun k => ?_
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.cons_zero]
      exact continuous_fst
    · simp only [Fin.cons_succ]
      exact (continuous_apply k).comp continuous_snd
  exact integral_prod (fun p : X × (Fin n → X) => F (Fin.cons p.1 p.2))
    ((hF.comp hc).integrable_of_hasCompactSupport (.of_compactSpace _))

/-- The product of a kernel along the steps of a path. -/
def path {n : ℕ} (K : C(X × X, 𝕜)) (σ : Fin (n + 1) → X) : 𝕜 :=
  ∏ k : Fin n, K (σ k.castSucc, σ k.succ)

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
  [T2Space X] in
theorem continuous_path {n : ℕ} (K : C(X × X, 𝕜)) : Continuous (path (n := n) K) :=
  continuous_finsetProd _ fun k _ => K.continuous.comp
    ((continuous_apply k.castSucc).prodMk (continuous_apply k.succ))

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
  [T2Space X] in
theorem path_cons {n : ℕ} (K : C(X × X, 𝕜)) (x : X) (τ : Fin (n + 1) → X) :
    path K (Fin.cons x τ : Fin (n + 1 + 1) → X) = K (x, τ 0) * path K τ := by
  unfold path
  rw [Fin.prod_univ_succ]
  congr 1

theorem integral_path (K : C(X × X, 𝕜)) (n : ℕ) (g : C(X × X, 𝕜)) :
    ∫ σ : Fin (n + 1 + 1) → X, path K σ * g (σ 0, σ (Fin.last _)) ∂Measure.pi (fun _ => ρ) =
      ∫ x, ∫ y, power ρ K n (x, y) * g (x, y) ∂ρ ∂ρ := by
  have hg (m : ℕ) (g : C(X × X, 𝕜)) :
      Continuous fun σ : Fin (m + 1) → X => g (σ 0, σ (Fin.last _)) :=
    g.continuous.comp ((continuous_apply _).prodMk (continuous_apply _))
  induction n generalizing g with
  | zero =>
    rw [integral_cons ρ (F := fun σ : Fin (0 + 1 + 1) → X => path K σ * g (σ 0, σ (Fin.last _)))
      ((continuous_path K).mul (hg _ g))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h := (measurePreserving_funUnique ρ (Fin 1)).integral_comp'
      (fun y => K (x, y) * g (x, y))
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun τ => ?_)) h
    dsimp only
    rw [path_cons, show path K τ = 1 from Fin.prod_univ_zero _, mul_one]
    rfl
  | succ n ih =>
    rw [integral_cons ρ (F := fun σ : Fin (n + 1 + 1 + 1) → X =>
      path K σ * g (σ 0, σ (Fin.last _))) ((continuous_path K).mul (hg _ g))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    let k : C(X × X, 𝕜) := ⟨fun p => K (x, p.1) * g (x, p.2),
      (K.continuous.comp (continuous_const.prodMk continuous_fst)).mul
        (g.continuous.comp (continuous_const.prodMk continuous_snd))⟩
    have h := ih k
    have he : ∫ τ : Fin (n + 1 + 1) → X, path K (Fin.cons x τ : Fin (n + 1 + 1 + 1) → X) *
        g ((Fin.cons x τ : Fin (n + 1 + 1 + 1) → X) 0,
          (Fin.cons x τ : Fin (n + 1 + 1 + 1) → X) (Fin.last _)) ∂Measure.pi (fun _ => ρ) =
        ∫ τ : Fin (n + 1 + 1) → X, path K τ * k (τ 0, τ (Fin.last _)) ∂Measure.pi (fun _ => ρ) := by
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      dsimp only
      rw [path_cons, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ]
      change _ = path K τ * (K (x, τ 0) * g (x, τ (Fin.last _)))
      ring
    dsimp only at he ⊢
    rw [he, h]
    have hc : Continuous fun p : X × X => power ρ K n (p.1, p.2) * k (p.1, p.2) :=
      (power ρ K n).continuous.mul k.continuous
    rw [integral_integral_swap (f := fun a b => power ρ K n (a, b) * k (a, b))
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [power_succ, comp_apply, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    change power ρ K n (a, y) * (K (x, a) * g (x, y)) = _
    ring

variable {ρ}

/-- The closed chain with an even number of layers. -/
theorem integral_cycle {K : C(X × X, 𝕜)} (hK : Hermitian K) (J : ℕ) :
    ∫ σ : Fin (2 * J + 1 + 1) → X, ∏ k, K (σ k, σ (k + 1)) ∂Measure.pi (fun _ => ρ) =
      ((square ρ (power ρ K J) : ℝ) : 𝕜) := by
  let g : C(X × X, 𝕜) := K.comp ⟨Prod.swap, continuous_swap⟩
  have hs (σ : Fin (2 * J + 1 + 1) → X) :
      ∏ k, K (σ k, σ (k + 1)) = path K σ * g (σ 0, σ (Fin.last _)) := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · exact Finset.prod_congr rfl fun k _ => by rw [Fin.coeSucc_eq_succ]
    · rw [Fin.last_add_one]
      rfl
  simp only [hs]
  rw [integral_path]
  have hp : power ρ K (2 * J + 1) = comp ρ (power ρ K J) (power ρ K J) := by
    rw [comp_power, two_mul]
  have hc : Continuous fun p : X × X => power ρ K (2 * J) (p.1, p.2) * K (p.2, p.1) :=
    (power ρ K (2 * J)).continuous.mul (K.continuous.comp continuous_swap)
  have ht : ∫ x, ∫ y, power ρ K (2 * J) (x, y) * g (x, y) ∂ρ ∂ρ =
      ∫ x, power ρ K (2 * J + 1) (x, x) ∂ρ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have h1 : power ρ K (2 * J + 1) = comp ρ (power ρ K (2 * J)) K :=
      (comp_power ρ K (2 * J) 0).symm.trans rfl
    rw [h1, comp_apply]
    rfl
  rw [ht, square, ← integral_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hp, comp_apply, ← integral_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [hK.comp_power J x y, RCLike.mul_conj]
  push_cast
  rfl

variable (ρ)

/-- Backward recursion along a chain with weights on layers and links. -/
def tail (φ : ℕ → C(X, 𝕜)) (G : ℕ → C(X × X, 𝕜)) : ℕ → ℕ → C(X, 𝕜)
  | 0, l => φ l
  | n + 1, l => φ l * act ρ (G l) (tail φ G n (l + 1))

theorem integral_chain (φ : ℕ → C(X, 𝕜)) (G : ℕ → C(X × X, 𝕜)) (n l : ℕ) :
    ∫ σ : Fin (n + 1) → X, (∏ k : Fin (n + 1), φ (l + k) (σ k)) *
      ∏ k : Fin n, G (l + k) (σ k.castSucc, σ k.succ) ∂Measure.pi (fun _ => ρ) =
        ∫ x, tail ρ φ G n l x ∂ρ := by
  have hc (n l : ℕ) (g : C(X, 𝕜)) : Continuous fun σ : Fin (n + 1) → X =>
      g (σ 0) * ((∏ k : Fin (n + 1), φ (l + k) (σ k)) *
        ∏ k : Fin n, G (l + k) (σ k.castSucc, σ k.succ)) := by
    refine (g.continuous.comp (continuous_apply _)).mul
      ((continuous_finsetProd _ fun k _ => (φ _).continuous.comp (continuous_apply k)).mul
        (continuous_finsetProd _ fun (k : Fin n) _ => (G _).continuous.comp
          ((continuous_apply k.castSucc).prodMk (continuous_apply k.succ))))
  have hgen (n : ℕ) : ∀ (l : ℕ) (g : C(X, 𝕜)),
      ∫ σ : Fin (n + 1) → X, g (σ 0) * ((∏ k : Fin (n + 1), φ (l + k) (σ k)) *
        ∏ k : Fin n, G (l + k) (σ k.castSucc, σ k.succ)) ∂Measure.pi (fun _ => ρ) =
          ∫ x, g x * tail ρ φ G n l x ∂ρ := by
    induction n with
    | zero =>
      intro l g
      have h := (measurePreserving_funUnique ρ (Fin 1)).integral_comp' (fun y => g y * φ l y)
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun σ => ?_)) h
      dsimp only
      rw [Fin.prod_univ_zero, mul_one, Fin.prod_univ_one]
      rfl
    | succ n ih =>
      intro l g
      rw [integral_cons ρ (hc (n + 1) l g)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      let k : C(X, 𝕜) := ⟨fun y => G l (x, y),
        (G l).continuous.comp (continuous_const.prodMk continuous_id)⟩
      have h := ih (l + 1) k
      have he (τ : Fin (n + 1) → X) :
          g ((Fin.cons x τ : Fin (n + 1 + 1) → X) 0) *
            ((∏ k : Fin (n + 1 + 1), φ (l + k) ((Fin.cons x τ : Fin (n + 1 + 1) → X) k)) *
              ∏ k : Fin (n + 1), G (l + k) ((Fin.cons x τ : Fin (n + 1 + 1) → X) k.castSucc,
                (Fin.cons x τ : Fin (n + 1 + 1) → X) k.succ)) =
          (g x * φ l x) * (k (τ 0) * ((∏ k : Fin (n + 1), φ (l + 1 + k) (τ k)) *
            ∏ k : Fin n, G (l + 1 + k) (τ k.castSucc, τ k.succ))) := by
        have h1 (i : Fin (n + 1)) : φ (l + (i.succ : Fin (n + 1 + 1)))
            ((Fin.cons x τ : Fin (n + 1 + 1) → X) i.succ) = φ (l + 1 + i) (τ i) := by
          rw [Fin.cons_succ, Fin.val_succ, show l + ((i : ℕ) + 1) = l + 1 + i by omega]
        have h2 (i : Fin n) : G (l + (i.succ : Fin (n + 1)))
            ((Fin.cons x τ : Fin (n + 1 + 1) → X) i.succ.castSucc,
              (Fin.cons x τ : Fin (n + 1 + 1) → X) i.succ.succ) =
            G (l + 1 + i) (τ i.castSucc, τ i.succ) := by
          rw [Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ, Fin.val_succ,
            show l + ((i : ℕ) + 1) = l + 1 + i by omega]
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun k : Fin (n + 1) => G (l + k) _)]
        simp only [h1, h2]
        change g x * ((φ l x * _) * (G l (x, τ 0) * _)) = (g x * φ l x) * (G l (x, τ 0) * _)
        ring
      simp only [he, integral_const_mul]
      rw [h]
      change (g x * φ l x) * (∫ y, G l (x, y) * tail ρ φ G n (l + 1) y ∂ρ) =
        g x * (φ l x * ∫ y, G l (x, y) * tail ρ φ G n (l + 1) y ∂ρ)
      ring
  have h := hgen n l 1
  simpa only [ContinuousMap.one_apply, one_mul] using h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
