module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut.Filter

/-! Filter preparation vectors with the same scalar heat window in
all fibers. Its finite-dimensional span recovers exactly the cubic
kernel, and both Gram forms are continuous over the law parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut

open Filter Module.End Set Submodule
open scoped Topology InnerProductSpace

variable {X I : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {T : ∀ x, E x →L[ℝ] E x} {u : ∀ x, I → E x} {C : ∀ x, Submodule ℝ (E x)}

def offset (T : ∀ x, E x →L[ℝ] E x) (r : ℝ) (x : X) : E x →ₗ[ℝ] E x :=
  (T x).toLinearMap - r • LinearMap.id

/-- Finite-dimensional Gram forms with the correct kernel. -/
structure Table (T : ∀ x, E x →L[ℝ] E x) (r : ℝ) (C : ∀ x, Submodule ℝ (E x))
    (w : ∀ x, I → E x) : Prop where
  gram : ∀ i j, Continuous (fun x => ⟪w x i,w x j⟫_ℝ)
  cross : ∀ i j, Continuous (fun x => ⟪offset T r x (w x i),w x j⟫_ℝ)
  shifted : ∀ i j,
    Continuous (fun x => ⟪offset T r x (w x i),offset T r x (w x j)⟫_ℝ)
  finite : ∀ x, FiniteDimensional ℝ (span ℝ (range (w x)) : Submodule ℝ (E x))
  kernel : ∀ x, span ℝ (range (w x)) ⊓ LinearMap.ker (offset T r x) =
    C x ⊓ eigenspace (T x).toLinearMap r

theorem table_of_filter (ht : ∀ x, Heat (T x))
    (hm : ∀ (n : ℕ) i j, Continuous (fun x => ⟪(T x ^ n) (u x i),u x j⟫_ℝ))
    (hc : ∀ x, ∀ v ∈ C x, T x v ∈ C x)
    (hu : ∀ x, (span ℝ (range (u x))).topologicalClosure = C x)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) {r : ℝ} (hr : f r = 1)
    {V : ∀ x, Submodule ℝ (E x)} [∀ x, FiniteDimensional ℝ (V x)]
    {A : ∀ x, E x →L[ℝ] E x} (ha : ∀ x, FilterMap (T x) (V x) f (A x)) :
    Table T r C (fun x i => A x (u x i)) := by
  have hn (i : I) : Continuous (fun x => ‖u x i‖) := by
    have h := hm 0 i i
    simp only [pow_zero,one_apply_eq_self,real_inner_self_eq_norm_sq] at h
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using h.sqrt
  have hg : ContinuousOn (fun t => (t - r) * f t) (Icc (-1 : ℝ) 1) :=
    (continuousOn_id.sub continuousOn_const).mul hf
  have hw (i : I) (x : X) := (ha x).acts (u x i)
  have hs (i : I) (x : X) := (hw i x).shift (ht x) r
  refine ⟨fun i j => ?_,fun i j => ?_,fun i j => ?_,
    fun x => (ha x).finite (u x),fun x => (ha x).kernel (ht x) hf hr (hc x) (hu x)⟩
  · exact continuous_pair ht (hn i) (hn j) (fun n => hm n i j) hf (hw i) hf (hw j)
  · exact continuous_pair ht (hn i) (hn j) (fun n => hm n i j) hg (hs i) hf (hw j)
  · exact continuous_pair ht (hn i) (hn j) (fun n => hm n i j) hg (hs i) hg (hs j)

/-- A fixed cutoff between energies three and four works in every
fiber. There is no regularity assumption at energy four. -/
theorem table (ht : ∀ x, Heat (T x)) [∀ x, FiniteDimensional ℝ (band (T x) 4)]
    (hm : ∀ (n : ℕ) i j, Continuous (fun x => ⟪(T x ^ n) (u x i),u x j⟫_ℝ))
    (hc : ∀ x, ∀ v ∈ C x, T x v ∈ C x)
    (hu : ∀ x, (span ℝ (range (u x))).topologicalClosure = C x) :
    ∃ w : ∀ x, I → E x, Table T (Real.exp (-3)) C w := by
  let f := fun t : ℝ => max 0 (t - Real.exp (-4)) / (Real.exp (-3) - Real.exp (-4))
  have hp : 0 < Real.exp (-3) - Real.exp (-4) := sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))
  have hf : ContinuousOn f (Icc (-1 : ℝ) 1) := by unfold f; fun_prop
  have he : f (Real.exp (-3)) = 1 := by
    unfold f
    rw [max_eq_right hp.le,div_self hp.ne']
  have hs (t : ℝ) (hne : f t ≠ 0) : Real.exp (-4) ≤ t := by
    by_contra! hn
    exact hne (by simp [f,max_eq_left (sub_nonpos.mpr hn.le)])
  choose A hA using fun x => (ht x).filter_band (L := 4) hs
  exact ⟨_,table_of_filter ht hm hc hu hf he hA⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut
