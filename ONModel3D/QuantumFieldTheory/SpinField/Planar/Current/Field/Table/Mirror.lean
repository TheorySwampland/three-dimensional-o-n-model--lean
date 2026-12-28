module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table.Switch
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Complex
import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Mixing

/-! A positive-field double label can be reflected away from two
ordinary partners on the same side. The uncentered complex reflection
form keeps the entire neutral double-charge coefficient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table

open MeasureTheory NonGaussian Threshold StatisticalMechanics
open PhaseDiagram PhaseDiagram.Decay
open Growth (table triple labels continuous_site)
open Critical.Charge (coord)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Charge.Tail (radius)
open scoped ComplexConjugate

variable {h : ℝ} {r : ℕ} {x y u v : Site}

theorem mirror (hh : 0 < h) (i : Fin 3) (k : ℤ) (hx : 2 * x i ≤ k) (hy : 2 * y i ≤ k)
    (hu : k ≤ 2 * u i) (hv : k ≤ 2 * v i) :
    let m := (Normal.axis i).mirror k
    table 0 1 (state h) {x,y} {u,v} ^ 2 ≤
      table 0 1 (state h) {x,y} {m x,m y} * table 0 1 (state h) {u,v} {m u,m v} := by
  let n := Normal.axis i
  have hr := Susceptibility.Kernel.reflected (N := 2) (by decide) betaChi_pos hh 0
  have hl : ({x,y} : Set Site) ⊆ {z | n.ht z ≤ k} := by
    rintro z (rfl|rfl) <;> assumption
  have hu' : ({u,v} : Set Site) ⊆ {z | k ≤ n.ht z} := by
    rintro z (rfl|rfl) <;> assumption
  have ht := Dipole.Reflection.complex_sq_le (ν := state h) hr n (le_refl k)
    (Set.finite_singleton y |>.insert x) hl (Set.finite_singleton v |>.insert u) hu'
    (F := fun σ => coord 0 1 (σ x) * coord 0 1 (σ y))
    (G := fun σ => coord 0 1 (σ u) * coord 0 1 (σ v))
    ((continuous_site ..).mul (continuous_site ..))
    (fun σ τ he => by rw [he (show x ∈ ({x,y} : Set Site) by simp),
      he (show y ∈ ({x,y} : Set Site) by simp)])
    ((continuous_site ..).mul (continuous_site ..))
    (fun σ τ he => by rw [he (show u ∈ ({u,v} : Set Site) by simp),
      he (show v ∈ ({u,v} : Set Site) by simp)])
  simp only [Growth.Chain.table_eq,labels,Multiset.insert_eq_cons,Multiset.map_cons,
    Multiset.map_singleton,Multiset.prod_cons,Multiset.prod_singleton]
  simpa only [map_mul,Function.comp_apply] using ht

theorem triple_mirror (hh : 0 < h) (i : Fin 3) (k : ℤ)
    (hx : 0 ≤ k ∧ k ≤ x i ∧ k ≤ y i ∨ k ≤ 0 ∧ x i ≤ k ∧ y i ≤ k) :
    let m := (Normal.axis i).mirror k
    triple 0 1 (state h) 0 x y ^ 2 ≤
      Charge.kernel (state h) (0 - m 0) * table 0 1 (state h) {x,y} {m x,m y} := by
  dsimp only
  rw [← double hh,triple]
  rcases hx with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · exact mirror hh i k (by simp; omega) (by simp; omega) (by omega) (by omega)
  rw [Growth.table_flip _ _ _ {0,0} {x,y},mul_comm]
  exact mirror hh i k (by omega) (by omega) (by simp; omega) (by simp; omega)

/-- The two bounds apply also beyond the scale of the calibration. -/
structure Shell (h : ℝ) (r : ℕ) (g G B : ℝ) : Prop where
  small : 0 < g
  large : 0 < G
  harmonic : 0 < B
  lower : ∀ z : Site, radius z ≤ r → g ≤ twoPoint (state h) z
  ordinary : ∀ z : Site, r ≤ radius z → twoPoint (state h) z ≤ G
  double : ∀ z : Site, r ≤ radius z → Charge.kernel (state h) z ≤ B^2

variable {g G B : ℝ}

theorem wick_bound (hh : 0 < h) (hs : Shell h r g G B)
    (h₁ : r ≤ radius (u-x)) (h₂ : r ≤ radius (u-y))
    (h₃ : r ≤ radius (v-x)) (h₄ : r ≤ radius (v-y)) :
    table 0 1 (state h) {x,y} {u,v} ≤ 2 * G^2 := by
  refine (wick hh x y u v).trans ?_
  rw [sq,two_mul]
  exact add_le_add
    (mul_le_mul (hs.ordinary _ h₄) (hs.ordinary _ h₁) (Split.pair_nonneg hh _) hs.large.le)
    (mul_le_mul (hs.ordinary _ h₂) (hs.ordinary _ h₃) (Split.pair_nonneg hh _) hs.large.le)

private theorem across (i : Fin 3) (k : ℤ)
    (hx : ((r:ℤ) ≤ k ∧ k ≤ x i ∧ k ≤ y i) ∨ (k ≤ -(r:ℤ) ∧ x i ≤ k ∧ y i ≤ k)) :
    r ≤ radius ((Normal.axis i).mirror k y - x) := by
  have ht := (Normal.axis i).ht_mirror k y
  simp only [Normal.axis_ht] at ht
  refine le_trans ?_ (Growth.coord_le _ i)
  rw [Pi.sub_apply]
  omega

theorem side (hh : 0 < h) (hs : Shell h r g G B) (i : Fin 3)
    (hx : ((r:ℤ) ≤ x i ∧ (r:ℤ) ≤ y i) ∨ (x i ≤ -(r:ℤ) ∧ y i ≤ -(r:ℤ))) :
    triple 0 1 (state h) 0 x y ≤ 2 * B * G := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ,
      ((r:ℤ) ≤ k ∧ k ≤ x i ∧ k ≤ y i) ∨ (k ≤ -(r:ℤ) ∧ x i ≤ k ∧ y i ≤ k) := by
    rcases hx with hp|hn
    · exact ⟨r,.inl ⟨le_rfl,hp⟩⟩
    · exact ⟨-r,.inr ⟨le_rfl,hn⟩⟩
  let m := (Normal.axis i).mirror k
  have ht := triple_mirror hh i k (x := x) (y := y) (by omega)
  have hk' : r ≤ radius (0 - m 0) := by
    unfold m
    rw [zero_sub,Growth.radius_neg,Growth.axis_mirror_zero]
    exact le_trans (by rw [Pi.single_eq_same]; omega) (Growth.coord_le _ i)
  have he : table 0 1 (state h) {x,y} {m x,m y} ≤ 2*G^2 :=
    wick_bound hh hs (across i k (by omega)) (across i k (by omega))
      (across i k (by omega)) (across i k (by omega))
  have hB := hs.harmonic
  have hG := hs.large
  apply le_of_sq_le_sq _ (by positivity)
  exact ht.trans ((mul_le_mul (hs.double _ hk') he (Trail.word_nonneg hh _ _)
    (sq_nonneg _)).trans (by nlinarith only [mul_nonneg (sq_nonneg B) (sq_nonneg G)]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table
