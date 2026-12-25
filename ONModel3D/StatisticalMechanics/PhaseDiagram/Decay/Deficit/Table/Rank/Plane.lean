module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Quarter
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The rank of the rows of the vertices with exactly three partner groups,
positive/rankgraph.md (1), by the functions orthogonal to all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank

open Finset Module

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem extend_add (S : Finset V) (f g : S → Fin 3 → ℝ) (v : V) :
    (if h : v ∈ S then (f + g) ⟨v, h⟩ else 0) =
      (if h : v ∈ S then f ⟨v, h⟩ else 0) + if h : v ∈ S then g ⟨v, h⟩ else 0 := by
  by_cases h : v ∈ S <;> simp [h]

omit [Fintype V] in
theorem extend_smul (S : Finset V) (a : ℝ) (f : S → Fin 3 → ℝ) (v : V) :
    (if h : v ∈ S then (a • f) ⟨v, h⟩ else 0) = a • if h : v ∈ S then f ⟨v, h⟩ else 0 := by
  by_cases h : v ∈ S <;> simp [h]

/-- The extension by zero. -/
def extend (S : Finset V) : (S → Fin 3 → ℝ) →ₗ[ℝ] (V → Fin 3 → ℝ) where
  toFun f v := if h : v ∈ S then f ⟨v, h⟩ else 0
  map_add' f g := funext (extend_add S f g)
  map_smul' a f := funext (extend_smul S a f)

/-- The scalar product of two rows. -/
def pairing : (V → Fin 3 → ℝ) →ₗ[ℝ] Module.Dual ℝ (V → Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun f w => ∑ v, ∑ c, f v c * w v c)
    (fun f g w => by simp only [Pi.add_apply, add_mul, sum_add_distrib])
    (fun a f w => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum])
    (fun f w w' => by simp only [Pi.add_apply, mul_add, sum_add_distrib])
    (fun a f w => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun v _ => sum_congr rfl fun c _ => by ring)

/-- Rows which join every vertex of `S` in each coordinate to two vertices
have at least three quarters of the full rank. -/
theorem plane_bound (S : Finset V) (W : Submodule ℝ (V → Fin 3 → ℝ)) (q : V → Fin 3 → V)
    (ne : ∀ i ∈ S, ∀ n, q i n ≠ i) (inj : ∀ i ∈ S, Function.Injective (q i))
    (same : ∀ i ∈ S, ∀ j ∈ S, ∀ n n', q i n = j → q j n' = i → n = n')
    (orth : ∀ f : V → Fin 3 → ℝ, (∀ v, v ∉ S → f v = 0) →
      (∀ w ∈ W, ∑ v, ∑ c, f v c * w v c = 0) →
      ∀ i ∈ S, ∀ c n, n ≠ c → f (q i n) c = f i c) : 9 * #S ≤ 4 * finrank ℝ W := by
  let ext := extend S
  let L : (S → Fin 3 → ℝ) →ₗ[ℝ] Module.Dual ℝ W := W.dualRestrict ∘ₗ pairing ∘ₗ ext
  let K : Fin 3 → Submodule ℝ (V → ℝ) := fun c =>
    { carrier := {g | (∀ v, v ∉ S → g v = 0) ∧ ∀ i ∈ S, ∀ n, n ≠ c → g (q i n) = g i}
      zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
      add_mem' := fun {f g} hf hg => ⟨fun v hv => by simp [hf.1 v hv, hg.1 v hv],
        fun i hi n hn => by simp [hf.2 i hi n hn, hg.2 i hi n hn]⟩
      smul_mem' := fun a f hf => ⟨fun v hv => by simp [hf.1 v hv],
        fun i hi n hn => by simp [hf.2 i hi n hn]⟩ }
  have hK : ∀ c, 4 * finrank ℝ (K c) ≤ #S := by
    intro c
    have h1 : c + 1 ≠ c := by revert c; decide
    have h2 : c + 2 ≠ c := by revert c; decide
    have h3 : c + 1 ≠ c + 2 := by revert c; decide
    have ty : ∀ n : Fin 2, (![c+1, c+2] : Fin 2 → Fin 3) n ≠ c := by
      intro n
      fin_cases n
      exacts [h1, h2]
    refine quarter S (fun i n => q i ((![c+1, c+2] : Fin 2 → Fin 3) n)) (fun i hi n => ne i hi _)
      (fun i hi h => h3 (inj i hi h)) ?_ (K c) (fun f hf => hf.1) fun f hf i hi n =>
        hf.2 i hi _ (ty n)
    intro i hi j hj n n' h h'
    have := same i hi j hj _ _ h h'
    fin_cases n <;> fin_cases n'
    exacts [rfl, absurd this h3, absurd this.symm h3, rfl]
  have hker : ∀ f ∈ LinearMap.ker L, ∀ c, (fun v => ext f v c) ∈ K c := by
    intro f hf c
    have zero : ∀ v, v ∉ S → ext f v = 0 := fun v hv => dite_eq_right hv
    refine ⟨fun v hv => congrFun (zero v hv) c, fun i hi n hn => ?_⟩
    exact orth (ext f) zero (fun w hw => congrArg (fun z : Module.Dual ℝ W => z ⟨w, hw⟩) hf) i hi c n hn
  let G : LinearMap.ker L →ₗ[ℝ] ((c : Fin 3) → K c) :=
    { toFun := fun f c => ⟨fun v => ext f.1 v c, hker f.1 f.2 c⟩
      map_add' := fun f g => by ext c v; simp
      map_smul' := fun a f => by ext c v; simp }
  have injG : Function.Injective G := by
    intro f g h
    apply Subtype.ext
    funext v c
    have := congrArg (fun z : (c : Fin 3) → K c => (z c).1 v.1) h
    simpa [G, ext, extend] using this
  have h1 := LinearMap.finrank_le_finrank_of_injective injG
  rw [Module.finrank_pi_fintype, Fin.sum_univ_three] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker L
  have h3 := (LinearMap.range L).finrank_le
  rw [Subspace.dual_finrank_eq] at h3
  have h4 : finrank ℝ (S → Fin 3 → ℝ) = 3 * #S := by
    rw [Module.finrank_pi_fintype]
    simp [mul_comm]
  have := hK 0
  have := hK 1
  have := hK 2
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank
end
