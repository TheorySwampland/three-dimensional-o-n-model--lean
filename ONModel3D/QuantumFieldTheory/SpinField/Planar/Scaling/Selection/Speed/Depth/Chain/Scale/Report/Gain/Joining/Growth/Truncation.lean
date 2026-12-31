module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Refresh

/-! A symmetry of the microscopic marginal only needs to respect the rows
that precede the first observation. Later calibration may vary by site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth


open Finset
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open scoped Classical

variable {I Ω : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {K : Ordered I A Ω} {l : ℕ} {f : (∀ i, A i) → ℝ}

def before (K : Ordered I A Ω) (l : ℕ) := univ.filter fun i => K.level i < l

omit [∀ i, Nonempty (A i)] in
private theorem discard (σ : Ω) (w₀ : (∀ i, A i))
    (hf : ∀ x y, Earlier K l x y → f x = f y) (S : Finset I)
    (hs : before K l ⊆ S) :
    K.eval σ w₀ S f = K.eval σ w₀ (before K l) f := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ht : S ⊆ before K l
    · rw [Subset.antisymm ht hs]
    obtain ⟨i,hi,hn⟩ := not_subset.mp ht
    obtain ⟨j,hj,hm⟩ := exists_max_image S K.level ⟨i,hi⟩
    have hn' : j ∉ before K l := fun h => hn (mem_filter.mpr
      ⟨mem_univ _,lt_of_le_of_lt (hm _ hi) (mem_filter.mp h).2⟩)
    have hu : Ordered.Uses (before K l) f :=
      fun x y he => hf x y fun k hk => he k (mem_filter.mpr ⟨mem_univ _,hk⟩)
    rw [K.remove σ w₀ hj hm f,hu.outside hn']
    exact ih _ (erase_ssubset hj) (fun _ hk =>
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hk hn',hs hk⟩)

theorem mean_before (σ : Ω) (w₀ : (∀ i, A i))
    (hf : ∀ x y, Earlier K l x y → f x = f y) :
    (K.law σ).mean f = K.eval σ w₀ (before K l) f := by
  rw [← discard σ w₀ hf univ (subset_univ _),Ordered.eval_all]
  rfl

structure Permutes (K : Ordered I A Ω) (l : ℕ) (σ τ : Ω)
    (u : Equiv.Perm (∀ i, A i)) (v : Equiv.Perm I) : Prop where
  prior : ∀ x y, Earlier K l x y → Earlier K l (u x) (u y)
  order : ∀ i, K.level (v i) = K.level i
  equality : ∀ i x y, (u x) (v i) = (u y) (v i) ↔ x i = y i
  row : ∀ i, K.level i < l → ∀ x,
    (K.kernel (v i) τ (u x)).mass (u x (v i)) = (K.kernel i σ x).mass (x i)

theorem Permutes.mean {σ τ : Ω} {u : Equiv.Perm (∀ i, A i)} {v : Equiv.Perm I}
    (h : Permutes K l σ τ u v) {g : (∀ i, A i) → ℝ}
    (hf : ∀ x y, Earlier K l x y → f x = f y)
    (hg : ∀ x y, Earlier K l x y → g x = g y)
    (he : ∀ x, f x = g (u x)) :
    (K.law σ).mean f = (K.law τ).mean g := by
  let w₀ : (∀ i, A i) := fun _ => Classical.ofNonempty
  rw [mean_before σ w₀ hf,mean_before τ (u w₀) hg]
  refine Fintype.sum_equiv u _ _ fun x => congrArg₂ (· * ·) ?_ (he x)
  refine Fintype.prod_equiv v _ _ fun i => ?_
  simp only [Ordered.slot,before,mem_filter,mem_univ,true_and,h.order,h.equality]
  split
  · exact (h.row _ ‹_› _).symm
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
