module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Floor

/-! Insert the two legs of the outer dipole into a signed local
magnetic word. The product of the two real cosines is the average of
the two orientations, with the same distance factors in both. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign

open QFTInfra.Foundation (Config Point)
open Critical.Interaction (radius)
open Reheat (profile)

variable {n N : ℕ} {P : FieldLaw 2} {B Δ : ℝ}

def product (P : FieldLaw 2) (s : Fin n → Bool) (x : Config 2 (n+2)) : ℝ :=
  (cosine P (append true s) x + cosine P (append false s) x) / 2

def average (s : Fin n → Bool) (l : Fin (n+2) → Fin 2) : ℝ :=
  (coefficient (append true s) l + coefficient (append false s) l) / 2

theorem average_cost (s : Fin n → Bool) :
    ∑ l, |average s l| ≤ (2:ℝ)^(n+2) := by
  have hb := add_le_add (cost (append true s)) (cost (append false s))
  rw [← Finset.sum_add_distrib] at hb
  simp only [average, abs_div, abs_of_pos (show (0:ℝ) < 2 from zero_lt_two), ← Finset.sum_div]
  exact (div_le_div_of_nonneg_right ((Finset.sum_le_sum fun _ _ => abs_add_le _ _).trans hb)
    zero_le_two).trans_eq (by ring)

theorem product_eq (P : FieldLaw 2) (s : Fin n → Bool) (x : Config 2 (n+2)) :
    product P s x = ∑ l, average s l * Component.limit P l x := by
  simp only [product, cosine, average, div_mul_eq_mul_div, add_mul, Finset.sum_add_distrib,
    ← Finset.sum_div]

theorem distances_tail {x : Config 2 (n+2)} {d : Fin (n+2) → ℝ}
    (h : Component.Distances x d) : Component.Distances (tail x) (tail d) :=
  ⟨fun i => h.interval (i.succ.succ), fun i j hij =>
    h.lower i.succ.succ j.succ.succ (fun e => hij (Fin.succ_injective _ (Fin.succ_injective _ e)))⟩

/-- Each external leg has distance weight one. -/
theorem expansions (s : Fin n → Bool) (x : Config 2 (n+2)) (d : Fin (n+2) → ℝ)
    (h : Component.Distances x d) (hd : d 0 = 1) (hd' : d 1 = 1) (hn : n+2 ≤ N) :
    Nonempty (Component.Expansion P Δ N (2^N)
      ((∏ i, tail d i ^ Δ) * cosine P s (tail x))) ∧
    Nonempty (Component.Expansion P Δ N (2^N)
      ((∏ i, tail d i ^ Δ) * product P s x)) := by
  have hm : n ≤ N := by omega
  refine ⟨⟨⟨n,hm,_,_,distances_tail h,coefficient s,
      (cost s).trans (pow_le_pow_right₀ one_le_two hm),rfl⟩⟩,
    ⟨⟨n+2,hn,x,d,h,average s,
      (average_cost s).trans (pow_le_pow_right₀ one_le_two hn),?_⟩⟩⟩
  rw [product_eq, Fin.prod_univ_succ (fun i => d i ^ Δ), Fin.prod_univ_succ, hd,
    show d (0 : Fin (n+1)).succ = 1 from hd', Real.one_rpow, one_mul, one_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign
