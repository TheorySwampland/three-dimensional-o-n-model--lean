module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Slit.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Under a partition into coloured cells the logarithm of the
moment bound grows at most linearly with the number of cells. The
scale of the moment depends only on sparsity and the colour count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Slit

open Finset Real
open Wall Wall.Colour
open Prior.Sheet Prior.Volume
open Plane (sample)

variable {I : Type} [Fintype I] {m n : ℕ} {J P : Finset Site}
    {t : I → Tile m} {p : I → ℕ} {Q A D : ℝ}

private theorem total (h : Colour J P t p n) (hd : Separated t p) (hp : Price D)
    (hs : Sparse (J ∪ pieces t univ) Q) (hf : Fixed Q A) (ha : 0 < A) :
    Moment (sample m).toMeasure (fun x => ∑ i, cost J t p i x)
      (1 + n*A) (1 + n*(1+D*10)^Fintype.card I) := by
  have hh := Moment.sum (range n) (F := fun j x => ∑ i ∈ row p j, cost J t p i x)
    (fun j _ => row_bound hd hp hs hf ha j)
  have he (x : Config) : (∑ j ∈ range n, ∑ i ∈ row p j, cost J t p i x) =
      ∑ i, cost J t p i x :=
    sum_fiberwise_of_maps_to (s := univ) (t := range n) (g := p)
      (fun i _ => mem_range.mpr (h.below i)) (fun i => cost J t p i x)
  simp only [he,card_range] at hh
  exact hh

private theorem size (hD : 0 < D) (n l : ℕ) :
    1 + (n:ℝ)*(1+D*10)^l + (3+(1+2*(n:ℝ))) ≤
      exp ((5+3*(n:ℝ)+D*10)*(1+(l:ℝ))) := by
  let b := 5+3*(n:ℝ)+D*10
  have hb : 0 ≤ b := by unfold b; positivity
  have h₁ : 1 ≤ (1+D*10)^l := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have h₂ : 1+D*10 ≤ b := by unfold b; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have h₃ : 5+3*(n:ℝ) ≤ b := le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ (5+3*(n:ℝ))*(1+D*10)^l := by
      linarith only [h₁,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n)]
    _ ≤ b*b^l := mul_le_mul h₃ (pow_le_pow_left₀ (by positivity) h₂ l) (by positivity) hb
    _ ≤ exp b * (exp b)^l := by
      have he := le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp b)
      exact mul_le_mul he (pow_le_pow_left₀ hb he l) (pow_nonneg hb _) (exp_pos _).le
    _ = _ := by rw [← exp_natCast_mul,← exp_add]; unfold b; congr 1; ring

def Scale (Q : ℝ) (n : ℕ) (A D : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] {m : ℕ} {J P : Finset Site} {t : I → Tile m} {p : I → ℕ},
    Colour J P t p n → Separated t p → Sparse (J ∪ pieces t univ) Q →
    J ⊆ box m → P ⊆ box m →
    Moment (sample m).toMeasure (gain m J P (pieces t univ)) A
      (exp (D * (1+(Fintype.card I:ℝ))))

theorem scale (hq : 0 ≤ Q) (n : ℕ) : ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ Scale Q n A D := by
  obtain ⟨A,ha,hf⟩ := fixed hq
  obtain ⟨D,hp⟩ := Wall.price
  have hD := hp.pos
  refine ⟨(1+n*A)+(1+2*n),5+3*n+D*10,by positivity,by positivity,?_⟩
  intro I _ m J P t p h hd hs hj hP
  have hh := h.accumulated hj hP n
  rw [show prior p n = univ from filter_true_of_mem (fun i _ => h.below i)] at hh
  have hm := (total h hd hp hs hf ha).add (Moment.likelihood hh)
  simp only [show ∀ a b : ℝ, a + (b-a) = b by intros; ring] at hm
  exact hm.enlarge (size hD n _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Slit
end
