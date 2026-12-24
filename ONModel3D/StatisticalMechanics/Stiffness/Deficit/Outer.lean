module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pin
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Graph
import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Latitude

/-! A graph with all spins fixed to the axis outside a set of sites. The edges
inside the set keep their interaction, and every other edge which touches
the set becomes a field along the axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory PhaseDiagram LeeYang
open FixedCenter (poleSpin poleSpin_apply)
open FixedCenter.Large.Cylinder (total edge edge_zero)
open Slab (pinned)
open scoped InnerProductSpace

variable {I E P K F : Type} [Fintype I] [Fintype E] [Fintype P] [Fintype K] [Fintype F]
  {N : ℕ+} {i j : Fin N} {u v : E → I} {u' v' : F → K} {J : E → ℝ} {h : I → ℝ} {e : K ⊕ P ≃ I}
  {ι : F → E}


/-- The edges with both endpoints in the first part. -/
structure IsInside (e : K ⊕ P ≃ I) (u v : E → I) (u' v' : F → K) (ι : F → E) : Prop where
  inj : Function.Injective ι
  source : ∀ b, u (ι b) = e (.inl (u' b))
  target : ∀ b, v (ι b) = e (.inl (v' b))
  full : ∀ f k l, u f = e (.inl k) → v f = e (.inl l) → f ∈ Set.range ι

/-- The axial value of a free spin, and zero at the fixed sites. -/
def axial (e : K ⊕ P ≃ I) (i : Fin N) (ζ : K → Spin N) (x : I) : ℝ :=
  Sum.elim (fun k => (ζ k).val i) (fun _ => 0) (e.symm x)

open scoped Classical in
/-- The strength of the edges which leave the set. -/
def load (e : K ⊕ P ≃ I) (u v : E → I) (J : E → ℝ) (ι : F → E) (k : K) : ℝ :=
  ∑ f, if f ∈ Set.range ι then 0 else
    J f * ((if u f = e (.inl k) then 1 else 0) + if v f = e (.inl k) then 1 else 0)

omit [Fintype I] [Fintype P] [Fintype K] in
theorem load_nonneg (hJ : ∀ f, 0 ≤ J f) (k : K) : 0 ≤ load e u v J ι k := by
  classical
  refine Finset.sum_nonneg fun f _ => ?_
  split_ifs <;> simp [hJ f]

omit [Fintype I] [Fintype P] in
open scoped Classical in
theorem sum_axial (ζ : K → Spin N) (x : I) :
    ∑ k, (if x = e (.inl k) then (1:ℝ) else 0) * (ζ k).val i = axial e i ζ x := by
  obtain ⟨y, rfl⟩ := e.surjective x
  simp only [axial, e.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
  cases y with
  | inl k =>
    simp only [Sum.inl.injEq, Sum.elim_inl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  | inr p => simp

omit [Fintype I] [Fintype P] [Fintype K] in
theorem pinned_inl (ζ : K → Spin N) (k : K) : pinned e i ζ (e (.inl k)) = ζ k :=
  joinSpins_left e _ _ k

omit [Fintype I] [Fintype P] [Fintype K] in
theorem pinned_inr (ζ : K → Spin N) (p : P) : pinned e i ζ (e (.inr p)) = poleSpin i :=
  joinSpins_right e _ _ p

omit [Fintype I] [Fintype P] [Fintype K] in
theorem inner_pole_right (s : Spin N) : ⟪s.val, (poleSpin i).val⟫_ℝ = s.val i := by
  rw [real_inner_comm]
  exact Length.inner_pole i s.val

omit [Fintype I] [Fintype E] [Fintype P] [Fintype K] [Fintype F] in
/-- An edge which is not inside reads at most one free spin. -/
theorem inner_outside (hι : IsInside e u v u' v' ι) (f : E) (hf : f ∉ Set.range ι) :
    ∃ c : ℝ, ∀ ζ : K → Spin N, ⟪(pinned e i ζ (u f)).val, (pinned e i ζ (v f)).val⟫_ℝ =
      axial e i ζ (u f) + axial e i ζ (v f) + c := by
  obtain ⟨x, hx⟩ := e.surjective (u f)
  obtain ⟨y, hy⟩ := e.surjective (v f)
  rw [← hx, ← hy]
  simp only [axial, e.symm_apply_apply]
  cases x with
  | inl k =>
    cases y with
    | inl l => exact absurd (hι.full f k l hx.symm hy.symm) hf
    | inr p => exact ⟨0, fun ζ => by simp only [pinned_inl, pinned_inr, inner_pole_right,
        Sum.elim_inl, Sum.elim_inr, add_zero]⟩
  | inr p =>
    cases y with
    | inl l => exact ⟨0, fun ζ => by
        rw [pinned_inl, pinned_inr, real_inner_comm, inner_pole_right]
        simp only [Sum.elim_inl, Sum.elim_inr, add_zero, zero_add]⟩
    | inr q => exact ⟨1, fun ζ => by
        rw [pinned_inr, pinned_inr, inner_pole_right, poleSpin_apply]
        simp only [Sum.elim_inr, zero_add]⟩

/-- The exponent with fixed outer spins. The constant depends neither on the rotation nor on
the free spins. -/
theorem exists_total_pinned (hι : IsInside e u v u' v' ι) (J : E → ℝ) (h : I → ℝ) :
    ∃ C : ℝ, ∀ (a : E → ℝ), (∀ f, f ∉ Set.range ι → a f = 0) → ∀ ζ : K → Spin N,
      total i j u v J a (pinned e i ζ) + (projection h i (pinned e i ζ) : ℂ) =
        total i j u' v' (J ∘ ι) (a ∘ ι) ζ +
          ((∑ k, (load e u v J ι k + h (e (.inl k))) * (ζ k).val i + C : ℝ) : ℂ) := by
  classical
  choose c hc using fun f : {f // f ∉ Set.range ι} => inner_outside (i := i) hι f.1 f.2
  let c' (f : E) : ℝ := if hf : f ∈ Set.range ι then 0 else J f * c ⟨f, hf⟩
  refine ⟨∑ f, c' f + ∑ p, h (e (.inr p)), fun a ha ζ => ?_⟩
  let τ := pinned e i ζ
  let g (f : E) : ℂ := (J f : ℂ) * edge i j (a f) (τ (u f)) (τ (v f))
  have h1 : ∑ f, g f = ∑ b, g (ι b) + ∑ f, if f ∈ Set.range ι then 0 else g f := by
    have hr : Finset.univ.filter (· ∈ Set.range ι) = Finset.univ.map ⟨ι, hι.inj⟩ := by
      ext x
      simp
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Set.range ι) g, hr, Finset.sum_map,
      Finset.sum_filter]
    simp only [Function.Embedding.coeFn_mk, ite_not]
  have h2 (b : F) : g (ι b) = ((J ∘ ι) b : ℂ) * edge i j ((a ∘ ι) b) (ζ (u' b)) (ζ (v' b)) := by
    simp only [g, τ, hι.source, hι.target, pinned_inl, Function.comp_apply]
  have h3 (f : E) : (if f ∈ Set.range ι then 0 else g f) =
      (((∑ k, (if f ∈ Set.range ι then 0 else J f * ((if u f = e (.inl k) then 1 else 0) +
        if v f = e (.inl k) then 1 else 0)) * (ζ k).val i) + c' f : ℝ) : ℂ) := by
    by_cases hf : f ∈ Set.range ι
    · simp only [ite_eq_left hf, c', dite_eq_left hf, zero_mul, Finset.sum_const_zero, add_zero,
        Complex.ofReal_zero]
    · simp only [ite_eq_right hf, c', dite_eq_right hf]
      have h4 := hc ⟨f, hf⟩ ζ
      simp only [g, τ, ha f hf, edge_zero, ← Complex.ofReal_mul]
      rw [h4, ← sum_axial, ← sum_axial]
      congr 1
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
  have h5 : projection h i τ = ∑ k, h (e (.inl k)) * (ζ k).val i + ∑ p, h (e (.inr p)) := by
    rw [projection, ← e.sum_comp, Fintype.sum_sum_type]
    simp only [τ, pinned_inl, pinned_inr, poleSpin_apply, mul_one]
  change ∑ f, g f + (projection h i τ : ℂ) = _
  rw [h1, h5, Finset.sum_congr rfl fun b _ => h2 b, Finset.sum_congr rfl fun f _ => h3 f]
  change total i j u' v' (J ∘ ι) (a ∘ ι) ζ + _ + _ = _
  rw [add_assoc]
  congr 1
  rw [← Complex.ofReal_sum, ← Complex.ofReal_add]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [← Finset.sum_mul, add_mul, Finset.sum_add_distrib, load]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
