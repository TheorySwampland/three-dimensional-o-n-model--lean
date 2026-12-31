module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density.Row
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Spread.Family
import Mathlib.Tactic

/-! A common offset works for all of the selected vertices. Its
existence follows by averaging the row losses before selecting any
of the paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density

open Finset Typical
open Resistance.Spread (Family dest dest_mem dest_injective)

variable {s H k n : ℕ} {X : Finset Site} {b : Fin 3}
    {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {p : Site →+ T} {β h τ ε a : ℝ} {σ : T → Spin N}

private theorem small {f : Site → Site → ℝ} {v z : ℝ} (hs : 0 < s)
    (hn : ∀ x ∈ X, ∀ y ∈ cube s, 0 ≤ f x y)
    (hf : ∀ x ∈ X, (∑ y ∈ cube s, f x y) ≤ v)
    (hd : (X.card:ℝ)*v ≤ (s:ℝ)^3*z) :
    ∃ y ∈ cube s, ∀ x ∈ X, f x y ≤ z := by
  by_contra! hc
  have he : (∑ y ∈ cube s, z) < ∑ y ∈ cube s, ∑ x ∈ X, f x y := by
    refine sum_lt_sum_of_nonempty (cube_nonempty hs) ?_
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hc y hy
    exact hxy.trans_le (single_le_sum (fun x hx => hn x hx y hy) hx)
  rw [sum_const,cube_card,nsmul_eq_mul,Nat.cast_pow,sum_comm] at he
  have hu := sum_le_sum hf
  rw [sum_const,nsmul_eq_mul] at hu
  exact he.not_ge (hu.trans hd)

theorem common (hβ : 0 < β) (hh : 0 < h) (ha : 0 < a) (hτ : 0 < τ)
    (hf : Family H k b X) (hs : 0 < s) (hH : 20*H ≤ s) (hn : 2*s ≤ n)
    (hd : (k:ℝ) * (ε * (n:ℝ)^7) ≤ (s:ℝ)^3 * ((a/8) * (τ*n) * (n:ℝ)^3))
    (he : Real.exp (-(τ*n)) ≤ a/8) (i : T)
    (hm : ∀ x ∈ X, 0 < Sign.field β p h σ (i+p x))
    (hA : ∀ x ∈ X, a * (n:ℝ)^3 ≤ Sign.diagonal β p h n (i+p x) σ)
    (hg : ∀ x ∈ X, Sign.gap β p h τ n (i+p x) (i+p x) σ ≤ ε * (n:ℝ)^7) :
    ∃ v ∈ cube s, ∀ x ∈ X,
      Real.exp (-(2*(τ*n))) ≤
        Sign.conduct β p h σ (i+p x + p (dest H b x v)) (i+p x) /
          Sign.field β p h σ (i+p x) := by
  let f x v := row β p h τ n (i+p x) σ (dest H b x v)
  have hu (x) (hx : x ∈ X) : ∑ y ∈ cube s, f x y ≤ ε * (n:ℝ)^7 := by
    have hsub : (cube s).image (dest H b x) ⊆ cube n := by
      intro u hu
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
      have ht := mem_cube.mp (dest_mem b hH (hf.inside hx) hy)
      exact mem_cube.mpr fun j => ⟨(ht j).1,(ht j).2.trans_le (by exact_mod_cast hn)⟩
    have hi : Set.InjOn (dest H b x) (cube s : Set Site) := (dest_injective H b x).injOn
    have h := sum_le_sum_of_subset_of_nonneg (f := row β p h τ n (i+p x) σ)
      hsub (fun _ _ _ => nonneg hβ hh _ _)
    rw [sum_image hi] at h
    exact h.trans (hg x hx)
  rw [← hf.count] at hd
  obtain ⟨v,hv,hv'⟩ := small hs (fun _ _ _ _ => nonneg hβ hh _ _) hu hd
  exact ⟨v,hv,fun x hx => ratio hβ hh ha hτ (by omega) _ (hm x hx) (hA x hx) he (hv' x hx)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density
end
