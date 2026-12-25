module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A periodic prism whose sides are multiples of the side of a dyadic torus is
tiled by copies of the torus. The energies differ only through the edges which
leave a copy, moderate.md, section 8, item 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure

open PhaseDiagram
open Large (prismMap)
open scoped InnerProductSpace

variable {N : ℕ+}

/-- A cycle is divided into intervals of length `B`. -/
theorem exists_interval {n B : ℕ} [NeZero n] [NeZero B] (h : B ∣ n) :
    ∃ (q : ℕ) (e : Fin q × ZMod B ≃ ZMod n), n = q * B ∧
      ∀ c (r : ZMod B), r.val + 1 < B → e (c, r + 1) = e (c, r) + 1 := by
  obtain ⟨q, rfl⟩ := h
  have hB : 0 < B := NeZero.pos B
  let f : Fin q × ZMod B → ZMod (B * q) := fun x => ((x.2.val + B * x.1.val : ℕ) : ZMod (B * q))
  have hlt (x : Fin q × ZMod B) : x.2.val + B * x.1.val < B * q := by
    have h1 := ZMod.val_lt x.2
    have h2 : B * (x.1.val + 1) ≤ B * q := Nat.mul_le_mul_left B x.1.isLt
    rw [Nat.mul_succ] at h2
    omega
  have hf : Function.Injective f := by
    intro x y hxy
    have h1 := congrArg ZMod.val hxy
    simp only [f] at h1
    rw [ZMod.val_natCast_of_lt (hlt x), ZMod.val_natCast_of_lt (hlt y)] at h1
    have h2 := congrArg (· % B) h1
    have h3 := congrArg (· / B) h1
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h2
    simp only [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at h3
    exact Prod.ext (Fin.ext h3) (ZMod.val_injective B h2)
  have hb : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, ZMod.card, mul_comm]
  refine ⟨q, Equiv.ofBijective f hb, mul_comm _ _, fun c r hr => ?_⟩
  change (((r + 1).val + B * c.val : ℕ) : ZMod (B * q)) = ((r.val + B * c.val : ℕ) : ZMod _) + 1
  have h1 : (r + 1).val = r.val + 1 := by
    have h2 : r + 1 = ((r.val + 1 : ℕ) : ZMod B) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [h2, ZMod.val_natCast_of_lt hr]
  rw [h1]
  push_cast
  ring

/-- Copies of the dyadic torus of index `k` in a prism. -/
structure Tiling (k n M : ℕ) where
  Copy : Type
  finite : Fintype Copy
  site : Copy × DyadicTorus k ≃ ZMod n × ZMod M × ZMod M
  next : ∀ c x i, (x i).val + 1 < 2^(k+2) →
    site (c, x + Pi.single i 1) = site (c, x) + prismMap n M (Pi.single i 1)

attribute [instance] Tiling.finite

theorem exists_tiling {k n M : ℕ} [NeZero n] [NeZero M] (hn : 2^(k+2) ∣ n) (hM : 2^(k+2) ∣ M) :
    Nonempty (Tiling k n M) := by
  obtain ⟨q, e, -, he⟩ := exists_interval hn
  obtain ⟨r, f, -, hf⟩ := exists_interval hM
  let s : (Fin q × Fin r × Fin r) × DyadicTorus k ≃ ZMod n × ZMod M × ZMod M :=
    { toFun := fun x => (e (x.1.1, x.2 0), f (x.1.2.1, x.2 1), f (x.1.2.2, x.2 2))
      invFun := fun y => (((e.symm y.1).1, (f.symm y.2.1).1, (f.symm y.2.2).1),
        ![(e.symm y.1).2, (f.symm y.2.1).2, (f.symm y.2.2).2])
      left_inv := fun x => by
        refine Prod.ext (by simp) (funext fun i => ?_)
        fin_cases i <;> simp
      right_inv := fun y => by simp }
  refine ⟨⟨Fin q × Fin r × Fin r, inferInstance, s, fun c x i hi => ?_⟩⟩
  fin_cases i
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa [s, prismMap] using he c.1 (x 0) hi
    · simp [s, prismMap]
    · simp [s, prismMap]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [s, prismMap]
    · simpa [s, prismMap] using hf c.2.1 (x 1) hi
    · simp [s, prismMap]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [s, prismMap]
    · simp [s, prismMap]
    · simpa [s, prismMap] using hf c.2.2 (x 2) hi

/-- A sum over the torus which reads one coordinate. -/
theorem sum_coordinate {B : ℕ} [NeZero B] (i : Fin 3) (f : ZMod B → ℝ) :
    ∑ x : Fin 3 → ZMod B, f (x i) = (B:ℝ)^2 * ∑ a, f a := by
  rw [← (Fin.insertNthEquiv (fun _ => ZMod B) i).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

namespace Tiling

variable {k n M : ℕ} (S : Tiling k n M) [NeZero n] [NeZero M]

theorem card_eq : (Fintype.card S.Copy : ℝ) * ((2:ℝ)^(k+2))^3 = n * M^2 := by
  have h := Fintype.card_congr S.site
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  have h1 : (Fintype.card S.Copy : ℝ) * ((2:ℝ)^(k+2))^3 = n * (M * M) := by exact_mod_cast h
  rw [h1]
  ring

/-- The energies of the prism and of the copies. -/
theorem abs_energy_sub_le (σ : ZMod n × ZMod M × ZMod M → Spin N) :
    |torusEnergy (prismMap n M) σ -
      ∑ c, torusEnergy (dyadicProjection k) fun x => σ (S.site (c, x))| ≤
        6 * ((2:ℝ)^(k+2))^2 * Fintype.card S.Copy := by
  have hu (s t : Spin N) : |⟪s.val, t.val⟫_ℝ| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_eq_of_mem_sphere s, norm_eq_of_mem_sphere t, one_mul]
  let last : ZMod (2^(k+2)) → ℝ := fun a => if a = -1 then 2 else 0
  have h1 (c : S.Copy) (x : DyadicTorus k) (i : Fin 3) :
      |⟪(σ (S.site (c, x))).val, (σ (S.site (c, x) + prismMap n M (Pi.single i 1))).val⟫_ℝ -
        ⟪(σ (S.site (c, x))).val, (σ (S.site (c, x + dyadicProjection k (Pi.single i 1)))).val⟫_ℝ| ≤
          last (x i) := by
    rw [dyadicProjection_step]
    by_cases hx : (x i).val + 1 < 2^(k+2)
    · rw [S.next c x i hx, sub_self, abs_zero]
      unfold last
      split_ifs <;> norm_num
    · have h2 : x i = -1 := by
        have h3 := ZMod.val_lt (x i)
        have h4 : (x i).val + 1 = 2^(k+2) := by omega
        have h5 := congrArg (Nat.cast (R := ZMod (2^(k+2)))) h4
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, Nat.cast_one] at h5
        exact eq_neg_of_add_eq_zero_left h5
      have h6 : last (x i) = 2 := by
        unfold last
        rw [h2, ite_eq_left rfl]
      rw [h6]
      refine (abs_sub _ _).trans ?_
      linarith only [hu (σ (S.site (c, x))) (σ (S.site (c, x) + prismMap n M (Pi.single i 1))),
        hu (σ (S.site (c, x))) (σ (S.site (c, x + Pi.single i 1)))]
  have h2 : torusEnergy (prismMap n M) σ = ∑ c, ∑ x, ∑ i : Fin 3,
      ⟪(σ (S.site (c, x))).val, (σ (S.site (c, x) + prismMap n M (Pi.single i 1))).val⟫_ℝ := by
    rw [torusEnergy, ← S.site.sum_comp, Fintype.sum_prod_type]
  rw [h2]
  unfold torusEnergy
  simp only [← Finset.sum_sub_distrib]
  have h3 (i : Fin 3) : ∑ x : DyadicTorus k, last (x i) = 2 * ((2:ℝ)^(k+2))^2 := by
    rw [sum_coordinate i last]
    simp [last, mul_comm]
  calc
    _ ≤ ∑ _c : S.Copy, ∑ x : DyadicTorus k, ∑ i : Fin 3, last (x i) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h1 c x i)))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm]
      simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

end Tiling

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure
end
