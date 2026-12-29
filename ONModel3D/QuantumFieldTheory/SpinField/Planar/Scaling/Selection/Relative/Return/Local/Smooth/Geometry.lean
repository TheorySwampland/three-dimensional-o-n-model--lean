module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Definition

/-! A compact family of separated real configurations has one depth
offset for all its lattice realizations. All coordinates use the
supremum norm in the fixed lattice directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

variable {q m : ℕ}

abbrev Axis (q : ℕ) := Fin q × Fin 3
abbrev Mesh (q : ℕ) := Axis q → ℤ
abbrev Region (q : ℕ) := Axis q → ℝ

def sites (z : Mesh q) (i : Fin q) : Site := fun d => z (i,d)
def positions (x : Region q) (i : Fin q) : Fin 3 → ℝ := fun d => x (i,d)
def separated (q : ℕ) : Set (Region q) := {x | Function.Injective (positions x)}

theorem continuous_positions (i : Fin q) :
    Continuous (fun x : Region q => positions x i) :=
  continuous_pi fun d => continuous_apply (i,d)

theorem open_separated : IsOpen (separated q) := by
  let I := {p : Fin q × Fin q // p.1 ≠ p.2}
  let U (i : I) := {x : Region q | positions x i.val.1 = positions x i.val.2}
  have he : separated q = ⋂ i : I, (U i)ᶜ := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · intro h i
      exact fun hx => i.property (h hx)
    intro h i j hij
    by_contra hn
    exact h ⟨(i,j),hn⟩ hij
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    (isClosed_eq (continuous_positions i.val.1) (continuous_positions i.val.2)).isOpen_compl

theorem sites_scale (z : Mesh q) (w : ℕ) :
    sites (w • z) = fun i => w • sites z i := rfl
private theorem sites_bound {x : Mesh q} {d : ℕ} {K : ℝ}
    (h : ‖Grid.point (width m) d x‖ ≤ K) (i : Fin q) :
    ‖sites x i‖ ≤ K*(width m:ℝ)^d := by
  have hp : 0 < (width m:ℝ)^d := pow_pos (Nat.cast_pos.mpr (width_pos m)) _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg ((norm_nonneg _).trans h) hp.le)).mpr fun j => ?_
  have hx := (norm_le_pi_norm (Grid.point (width m) d x) (i,j)).trans h
  rw [Grid.point,Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hx
  exact (Int.norm_eq_abs _).le.trans hx

private theorem spacing_bound (x : Mesh q) (d : ℕ) (i j : Fin q) :
    ‖positions (Grid.point (width m) d x) i - positions (Grid.point (width m) d x) j‖ ≤
      ‖sites x i-sites x j‖/(width m:ℝ)^d := by
  have hp : 0 < (width m:ℝ)^d := pow_pos (Nat.cast_pos.mpr (width_pos m)) _
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hp.le)).mpr fun t => ?_
  simp only [Pi.sub_apply,positions,Grid.point,← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos hp]
  refine div_le_div_of_nonneg_right ?_ hp.le
  simpa only [Pi.sub_apply,sites,Int.norm_eq_abs,Int.cast_sub] using
    norm_le_pi_norm (sites x i-sites x j) t

variable {K : Set (Region q)}

private theorem lower_bound (hb : 1 < (width m:ℝ)) (hK : IsCompact K)
    (hs : K ⊆ separated q) (i j : Fin q) :
    ∃ d : ℕ, ∀ x ∈ K, i ≠ j →
      1 ≤ ‖positions x i-positions x j‖*(width m:ℝ)^d := by
  by_cases h : i = j
  · exact ⟨0,fun _ _ hn => False.elim (hn h)⟩
  rcases K.eq_empty_or_nonempty with he|he
  · exact ⟨0,fun _ hx => (Set.notMem_empty _ (he ▸ hx)).elim⟩
  let D (x : Region q) := ‖positions x i-positions x j‖
  have hc : Continuous D := ((continuous_positions i).sub (continuous_positions j)).norm
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn he hc.continuousOn
  have hx' : 0 < D x := norm_sub_pos_iff.mpr (fun hg => h (hs hx hg))
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (1/D x) hb
  refine ⟨d,fun y hy _ => ((div_lt_iff₀' hx').mp hd).le.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hmin hy) (by positivity)
theorem depth (hb : 1 < (width m:ℝ)) (hK : IsCompact K) (hs : K ⊆ separated q) :
    ∃ d : ℕ, ∃ C : ℝ, ∀ n ≥ d, ∀ x : Mesh q, Grid.point (width m) n x ∈ K →
      (∀ i, ‖sites x i‖ ≤ C*(width m:ℝ)^(n-d)) ∧
      (∀ i j, i ≠ j → (width m:ℝ)^(n-d) ≤ ‖sites x i-sites x j‖) := by
  choose D hD using lower_bound hb hK hs
  let d := univ.sup fun i => univ.sup (D i)
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨d,R*(width m:ℝ)^d,fun n hn x hx => ?_⟩
  have he : (width m:ℝ)^d * (width m:ℝ)^(n-d) = (width m:ℝ)^n := by
    rw [← pow_add,Nat.add_sub_of_le hn]
  constructor
  · intro i
    rw [mul_assoc,he]
    exact sites_bound (hR _ hx) i
  intro i j hij
  have hd : D i j ≤ d :=
    (le_sup (f := D i) (mem_univ j)).trans (le_sup (f := fun i => univ.sup (D i)) (mem_univ i))
  have hp : 0 < (width m:ℝ)^n := pow_pos (Nat.cast_pos.mpr (width_pos m)) _
  have hh := mul_le_mul_of_nonneg_right
    ((hD i j _ hx hij).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le hd) (norm_nonneg _)))
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) (width m)) (n-d))
  rw [one_mul,mul_assoc,he] at hh
  exact hh.trans ((le_div_iff₀ hp).mp (spacing_bound x n i j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
