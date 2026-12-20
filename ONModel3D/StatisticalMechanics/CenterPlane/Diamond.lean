module

public import ONModel3D.StatisticalMechanics.CenterPlane.Endpoint
public import ONModel3D.StatisticalMechanics.CenterPlane.Backward
public import ONModel3D.StatisticalMechanics.CenterPlane.Diagonal
public import ONModel3D.StatisticalMechanics.CenterPlane.Symmetry

/-! Simultaneous propagation for two perpendicular planes in
center-plane/diamond.md, lines 57–83. Neither stationarity nor a Markov
property of the first law is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {k l : Fin 3} {D : Finset Site} {x : Site}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}
variable {a : Site} {r : ℕ}

theorem known_vertex (hN : 2 ≤ N.val) (hβ : 0 < β) (hkl : k ≠ l)
    (ck : Comparison β k μ ν) (cl : Comparison β l μ ν)
    (hk : KnownBand β k l μ ν r) (hl : KnownBand β l k μ ν r)
    (hak : a k = 0) (hal : a l = 0) (hr : 1 ≤ r) :
    Known β k μ ν (vertex k l a r 0) := by
  let D := triangle k l a r
  let δ (σ : SpinConfiguration N) (i : ℕ) :=
    discrepancy β μ ν D σ (across k l a r i)
  have hdk : (D : Set Site) ⊆ cap k l r := fun _ hy => (triangle_subset k l a r hy).1
  have hdl : (D : Set Site) ⊆ cap l k r := fun _ hy => (triangle_subset k l a r hy).2
  have ha := (hk.agrees ck hβ hkl).mono hdk
  have hx : vertex k l a r 0 ∈ plane k := by simp [plane,vertex_k hkl hak]
  have hxl : |vertex k l a r 0 l| = (r : ℤ) := by simp [vertex_l hkl hal]
  have hy : vertex k l a r r ∈ plane l := by simp [plane,vertex_l hkl hal]
  have hyk : |vertex k l a r r k| = (r : ℤ) := by simp [vertex_k hkl hak]
  have hm : vertex k l a r 0 ∈ D := vertex_mem hkl hak hal (Nat.zero_le r)
  refine hk.known_of_completion ck hβ hkl hx hxl hdk hm ?_
  intro τ
  refine exists_completion_zero hN hkl hak hal hr τ δ
    (hk.span ck hβ hkl hx hxl hdk hm) ?_ ?_
  · intro σ
    unfold δ
    rw [across_last k l a hr]
    exact hl.span cl hβ hkl.symm hy hyk hdl (vertex_mem hkl hak hal le_rfl) σ
  · exact fun σ _ hi hir => diagonal_span ck.left ck.right hβ hkl hak hal ha σ hi hir

theorem KnownBand.extend (hN : 2 ≤ N.val) (hβ : 0 < β) (hkl : k ≠ l)
    (ck : Comparison β k μ ν) (cl : Comparison β l μ ν)
    (hk : KnownBand β k l μ ν r) (hl : KnownBand β l k μ ν r) :
    KnownBand β k l μ ν (r+1) := by
  rintro y ⟨hy,ht⟩
  by_cases hn : |y l| < (r:ℤ)
  · exact hk y ⟨hy,hn⟩
  rw [abs_lt] at ht
  rw [abs_lt] at hn
  by_cases hr : 1 ≤ r
  · rcases (show y l = (r:ℤ) ∨ y l = -(r:ℤ) by omega) with he | he
    · obtain ⟨a,hak,hal,ha⟩ := exists_vertex hkl hy he
      rw [← ha]
      exact known_vertex hN hβ hkl ck cl hk hl hak hal hr
    · obtain ⟨a,hak,hal,ha⟩ := exists_vertex_reflect hkl hy he
      apply known_reflect hkl cl
      rw [← ha]
      exact known_vertex hN hβ hkl ck cl hk hl hak hal hr
  · exact known_intersection hkl cl (show y l = 0 by omega)

theorem known_bands (hN : 2 ≤ N.val) (hβ : 0 < β) (hkl : k ≠ l)
    (ck : Comparison β k μ ν) (cl : Comparison β l μ ν) (r : ℕ) :
    KnownBand β k l μ ν r ∧ KnownBand β l k μ ν r := by
  induction r with
  | zero =>
    have he {a b : Fin 3} : KnownBand β a b μ ν 0 := by
      rintro x ⟨_,hx⟩
      exact False.elim ((abs_nonneg (x b)).not_gt (by simpa using hx))
    exact ⟨he,he⟩
  | succ r ih =>
    exact ⟨ih.1.extend hN hβ hkl ck cl ih.2,ih.2.extend hN hβ hkl.symm cl ck ih.1⟩

/-- The plane marginals are compared separately. No joint marginal on their
union is assumed. -/
theorem eq_of_perpendicular (hN : 2 ≤ N.val) (hβ : 0 < β) (hkl : k ≠ l)
    (ck : Comparison β k μ ν) (cl : Comparison β l μ ν) : μ = ν := by
  apply ck.eq_of_known hβ
  intro y hy
  apply (known_bands hN hβ hkl ck cl ((y l).natAbs+1)).1 y
  exact ⟨hy,by simp⟩

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
