module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Path

/-! A change of one real coordinate has the same uniform bound on the
modulus of the complex branch and fixes all other branches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

open Mesh

def Agree (i : Index E) (W W' : Sample m (Index E)) : Prop :=
  ∀ l, l ≠ i → ∀ j : Fin m, X W (j.val+1) l = X W' (j.val+1) l

def Near (d : ℝ) (i : Index E) (W W' : Sample m (Index E)) : Prop :=
  ∀ j : Fin m, |X W (j.val+1) i - X W' (j.val+1) i| ≤ d

variable {i : Index E} {W W' : Sample m (Index E)}

theorem Agree.point_eq (h : Agree i W W') {l : Branch E} (hl : l ≠ i.1) (j : Fin m) :
    point (X W (j.val+1)) l = point (X W' (j.val+1)) l := by
  have he (a : Fin 2) := h (l,a) (fun he => hl (congrArg Prod.fst he)) j
  rw [point, point, he, he]

theorem Agree.radii_eq (h : Agree i W W') (G : Graph N V E) (q : Base N V E) (Δ : ℝ)
    {l : Side E} (hl : (l,true) ≠ i.1) :
    radii (G.path Δ (q,W)) l = radii (G.path Δ (q,W')) l := by
  funext j
  simp only [radii, Graph.path, Graph.Z, h.point_eq hl j]

theorem Agree.point_near (h : Agree i W W') (hd : 0 ≤ d) (hne : Near d i W W')
    (l : Branch E) (j : Fin m) :
    ‖point (X W (j.val+1)) l - point (X W' (j.val+1)) l‖ ≤ d := by
  have he (k : Index E) :
      |X W (j.val+1) k - X W' (j.val+1) k| ≤ d := by
    by_cases hk : k = i
    · rw [hk]
      exact hne j
    · rw [h k hk j, sub_self, abs_zero]
      exact hd
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, point]
  by_cases h₀ : (l,0) = i
  · have h₁ : (l,1) ≠ i := by rw [← h₀]; simp
    rw [h _ h₁ j, sub_self, abs_zero, add_zero]
    exact he _
  · rw [h _ h₀ j, sub_self, abs_zero, zero_add]
    exact he _

theorem Agree.radii_near (h : Agree i W W') (hd : 0 ≤ d) (hne : Near d i W W')
    (G : Graph N V E) (q : Base N V E) (Δ : ℝ) (l : Side E) (j : Fin m) :
    |radii (G.path Δ (q,W)) l j - radii (G.path Δ (q,W')) l j| ≤ d := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  simp only [Graph.path, Graph.Z, add_sub_add_left_eq_sub]
  exact h.point_near hd hne _ j

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end
