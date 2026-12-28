module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Division

/-! Continuous inequalities of germs extend from the complement
of the coordinate hyperplanes. Use this to cancel arbitrary
monomial factors without dividing at a zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter Finsupp
open scoped Topology

variable {ι : Type} [Fintype ι] {f g : (ι → ℝ) → ℝ}

omit [Fintype ι] in
@[elab_as_elim]
theorem mono_induction {p : (ι →₀ ℕ) → Prop} (a : ι →₀ ℕ)
    (zero : p 0) (step : ∀ a i, p a → p (a + single i 1)) : p a := by
  induction a using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i b a _ hb ih =>
    clear hb
    induction b with
    | zero => simpa using ih
    | succ n hn => rw [single_add,← add_assoc]; exact step _ _ hn

theorem mono_ne (a : ι →₀ ℕ) {x : ι → ℝ} (hx : ∀ i, x i ≠ 0) : mono a x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)

private theorem perturb (x : ι → ℝ) :
    Tendsto (fun t : ℝ => fun i => x i + t) (𝓝[≠] 0) (𝓝 x) ∧
      ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i, x i + t ≠ 0 := by
  constructor
  · apply tendsto_pi_nhds.mpr
    intro i
    simpa only [id_eq,add_zero] using
      ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)).const_add (x i))
  apply eventually_all.mpr
  intro i
  by_cases h : x i = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [h,zero_add]
    exact ht
  exact ((continuousAt_const.add continuousAt_id).eventually_ne
    (by simpa using h : x i + 0 ≠ 0)).filter_mono nhdsWithin_le_nhds

theorem dense_le (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : ∀ᶠ x in 𝓝 0, (∀ i, x i ≠ 0) → f x ≤ g x) :
    ∀ᶠ x in 𝓝 0, f x ≤ g x := by
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt,
    eventually_eventually_nhds.mpr h] with x hx hy he
  obtain ⟨ht,hn⟩ := perturb x
  exact le_of_tendsto_of_tendsto (hx.continuousAt.tendsto.comp ht)
    (hy.continuousAt.tendsto.comp ht) (hn.mp (ht.eventually he))

theorem dense_eq (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : ∀ᶠ x in 𝓝 0, (∀ i, x i ≠ 0) → f x = g x) :
    ∀ᶠ x in 𝓝 0, f x = g x := by
  have h₁ := dense_le hf hg (h.mono fun _ he h' => (he h').le)
  have h₂ := dense_le hg hf (h.mono fun _ he h' => (he h').ge)
  exact (h₁.and h₂).mono fun _ he => le_antisymm he.1 he.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
