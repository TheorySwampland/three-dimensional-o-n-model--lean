module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position.Definition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Data.Fintype.Quotient

/-! The clusters of a position table and the rank gained from the differences
inside the clusters, positive/rankgraph.md, the layer costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer

open Module Position
open scoped Finset

variable {V W m : Type}


/-- Two vertices of the first kind at distance at most `w` in every coordinate. -/
def Step (P : Set V) (x : V × Fin 3 → ℤ) (w : ℝ) (i j : V) : Prop :=
  i ∈ P ∧ j ∈ P ∧ ∀ a, |(x (i, a) : ℝ) - x (j, a)| ≤ w

/-- The clusters at the scale `w`; the vertices outside `P` stay alone. -/
def Cluster (P : Set V) (x : V × Fin 3 → ℤ) (w : ℝ) : Type := Quot (Step P x w)

instance [Finite V] (P : Set V) (x : V × Fin 3 → ℤ) (w : ℝ) : Finite (Cluster P x w) :=
  inferInstanceAs (Finite (Quot _))

instance [Finite V] (P : Set V) (x : V × Fin 3 → ℤ) (w : ℝ) : Fintype (Cluster P x w) :=
  Fintype.ofFinite _

/-- The cluster of a vertex. -/
def cluster (P : Set V) (x : V × Fin 3 → ℤ) (w : ℝ) (i : V) : Cluster P x w := Quot.mk _ i

theorem cluster_surjective (P : Set V) (x : V × Fin 3 → ℤ) (w : ℝ) :
    Function.Surjective (cluster P x w) := Quot.mk_surjective

open scoped Classical in
/-- The coordinates of the vertices with the same image are put together. -/
def push [Fintype V] (f : V → W) : (V × Fin 3 → ℝ) →ₗ[ℝ] (W × Fin 3 → ℝ) where
  toFun u q := ∑ i with f i = q.1, u (i, q.2)
  map_add' u v := by ext q; simp [Finset.sum_add_distrib]
  map_smul' a u := by ext q; simp [Finset.mul_sum]

theorem push_single [Fintype V] [DecidableEq V] [DecidableEq W] (f : V → W) (i : V) (a : Fin 3) :
    push f (Pi.single (i, a) 1) = Pi.single (f i, a) 1 := by
  classical
  ext ⟨q, b⟩
  simp only [push, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Prod.mk.injEq]
  by_cases hb : b = a
  · subst hb
    by_cases hq : q = f i
    · subst hq; simp
    · simp only [and_true, hq, ite_false]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [ite_eq_right]
      rintro rfl
      exact hq (Finset.mem_filter.mp hk).2.symm
  · simp [hb]

theorem push_surjective [Fintype V] [Fintype W] {f : V → W} (hf : Function.Surjective f) :
    Function.Surjective (push f) := by
  classical
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← (Pi.basisFun ℝ (W × Fin 3)).span_eq, Submodule.span_le]
  rintro _ ⟨⟨q, a⟩, rfl⟩
  obtain ⟨i, rfl⟩ := hf q
  exact ⟨Pi.single (i, a) 1, by rw [push_single, Pi.basisFun_apply]⟩

theorem finrank_ker_push [Fintype V] [Fintype W] {f : V → W} (hf : Function.Surjective f) :
    finrank ℝ (LinearMap.ker (push f)) + 3 * Fintype.card W = 3 * Fintype.card V := by
  have h := LinearMap.finrank_range_add_finrank_ker (push f)
  rw [LinearMap.range_eq_top.mpr (push_surjective hf), finrank_top] at h
  simp only [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h
  omega

theorem ker_push_le [Fintype V] [Fintype W] [DecidableEq V] {f : V → W} (hf : Function.Surjective f)
    (D : Submodule ℝ (V × Fin 3 → ℝ))
    (hD : ∀ i j a, f i = f j → (Pi.single (i, a) 1 - Pi.single (j, a) 1 : V × Fin 3 → ℝ) ∈ D) :
    LinearMap.ker (push f) ≤ D := by
  classical
  intro u hu
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  have h0 : ∑ q : V × Fin 3, u q • (Pi.single (s (f q.1), q.2) 1 : V × Fin 3 → ℝ) = 0 := by
    have hu : ∀ q a, ∑ i with f i = q, u (i, a) = 0 := fun q a => congrFun (LinearMap.mem_ker.mp hu) (q, a)
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := f)]
    refine Finset.sum_eq_zero fun q _ => ?_
    have : ∀ i ∈ Finset.univ.filter (fun i => f i = q), u (i, a) •
        (Pi.single (s (f i), a) 1 : V × Fin 3 → ℝ) = u (i, a) • Pi.single (s q, a) 1 := fun i hi => by
      rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl this, ← Finset.sum_smul, hu, zero_smul]
  have h1 : u = ∑ q : V × Fin 3, u q •
      (Pi.single q 1 - Pi.single (s (f q.1), q.2) 1 : V × Fin 3 → ℝ) := by
    simp only [smul_sub, Finset.sum_sub_distrib, h0, sub_zero]
    ext p
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h1]
  exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hD q.1 _ q.2 (hs _).symm)

/-- A space of rows which contains the differences inside the fibres of `f`. -/
theorem finrank_push_add [Fintype V] [Fintype W] {f : V → W} (hf : Function.Surjective f)
    (D : Submodule ℝ (V × Fin 3 → ℝ)) (hD : LinearMap.ker (push f) ≤ D) :
    finrank ℝ (D.map (push f)) + 3 * Fintype.card V = finrank ℝ D + 3 * Fintype.card W := by
  have h := LinearMap.finrank_range_add_finrank_ker ((push f).domRestrict D)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have h2 := (Submodule.comapSubtypeEquivOfLe hD).finrank_eq
  have h3 := finrank_ker_push hf
  rw [h2] at h
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer
end
