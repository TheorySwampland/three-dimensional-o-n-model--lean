module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut

/-! A family of magnetic preparations need only detect the eigenspace
at the chosen energy. Include its heat translates in the window labels.
The closed span of those translates is invariant, so the orthogonal
remainder of an eigenvector is again an eigenvector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut

open Module.End Set Submodule
open scoped InnerProductSpace

section
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {C : Submodule ℝ E} {u : I → E}

def orbit (T : E →L[ℝ] E) (u : I → E) (i : ℕ × I) : E := (T ^ i.1) (u i.2)

def cyclic (T : E →L[ℝ] E) (u : I → E) : Submodule ℝ E :=
  (span ℝ (range (orbit T u))).topologicalClosure

theorem orbit_mem (T : E →L[ℝ] E) (u : I → E) (i : ℕ × I) : orbit T u i ∈ cyclic T u :=
  le_topologicalClosure _ (subset_span (mem_range_self i))

theorem initial_mem (T : E →L[ℝ] E) (u : I → E) (i : I) : u i ∈ cyclic T u := by
  simpa [orbit] using orbit_mem T u (0,i)

theorem cyclic_invariant (T : E →L[ℝ] E) (u : I → E) : ∀ v ∈ cyclic T u, T v ∈ cyclic T u := by
  suffices h : cyclic T u ≤ (cyclic T u).comap T.toLinearMap from fun _ hv => h hv
  refine topologicalClosure_minimal _ (span_le.mpr ?_)
    ((span ℝ (range (orbit T u))).isClosed_topologicalClosure.preimage T.continuous)
  rintro _ ⟨⟨n,i⟩,rfl⟩
  change T ((T ^ n) (u i)) ∈ cyclic T u
  simpa only [orbit,pow_succ'] using! orbit_mem T u (n+1,i)

def Detects (T : E →L[ℝ] E) (r : ℝ) (C : Submodule ℝ E) (u : I → E) : Prop :=
  ∀ e ∈ C ⊓ eigenspace T.toLinearMap r, (∀ i, ⟪u i,e⟫_ℝ = 0) → e = 0

theorem Detects.cyclic_kernel {L r : ℝ} [FiniteDimensional ℝ (band T L)]
    (hd : Detects T r C u) (h : Heat T) (hw : cyclic T u ≤ C)
    (hr : Real.exp (-L) < r) :
    cyclic T u ⊓ eigenspace T.toLinearMap r = C ⊓ eigenspace T.toLinearMap r := by
  let W : Submodule ℝ E := cyclic T u ⊓ band T L
  have : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le
    (S₂ := band T L) inf_le_right
  have htw (z) (hz : z ∈ W) : T z ∈ W :=
    ⟨cyclic_invariant T u _ hz.1,band_invariant T L _ hz.2⟩
  let f := fun t : ℝ => max 0 (t - Real.exp (-L))
  have hf : ContinuousOn f (Icc (-1 : ℝ) 1) := by unfold f; fun_prop
  have hs (t : ℝ) (hne : f t ≠ 0) : Real.exp (-L) ≤ t := by
    by_contra! hn
    exact hne (by simp [f,max_eq_left (sub_nonpos.mpr hn.le)])
  have hne : f r ≠ 0 := ne_of_gt (lt_max_of_lt_right (sub_pos.mpr hr))
  obtain ⟨A,hA⟩ := h.filter_band (L := L) hs
  have ha (i : I) : A (u i) ∈ W := by
    refine ⟨?_,hA.mem _⟩
    exact (hA.acts _).mem h hf (span ℝ (range (orbit T u))).isClosed_topologicalClosure
      (cyclic_invariant T u) (initial_mem T u i)
  refine le_antisymm (inf_le_inf_right _ hw) ?_
  intro x hx
  let p := W.starProjection x
  have hp : p ∈ W := W.starProjection_apply_mem x
  have ho : x - p ∈ Wᗮ := W.sub_starProjection_mem_orthogonal x
  have ht : T (x - p) ∈ Wᗮ := by
    intro z hz
    exact (h.symmetric z (x - p)).symm.trans (ho _ (htw z hz))
  have hx' : T x = r • x := mem_eigenspace_iff.mp hx.2
  have hb : T (x - p) - r • (x - p) ∈ W := by
    rw [map_sub,hx',smul_sub,sub_sub_sub_cancel_left]
    exact W.sub_mem (W.smul_mem _ hp) (htw p hp)
  have he : x - p ∈ eigenspace T.toLinearMap r := by
    have he' := Wᗮ.sub_mem ht (Wᗮ.smul_mem r ho)
    exact mem_eigenspace_iff.mpr (sub_eq_zero.mp (inner_self_eq_zero.mp (he' _ hb)))
  have hz : x - p = 0 := by
    refine hd _ ⟨C.sub_mem hx.1 (hw hp.1),he⟩ fun i => ?_
    have hb' := ho _ (ha i)
    rw [hA.acts _ r _ he] at hb'
    exact (mul_eq_zero.mp hb').resolve_left hne
  exact ⟨(sub_eq_zero.mp hz).symm ▸ hp.1,hx.2⟩
end

section
variable {X I : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {T : ∀ x, E x →L[ℝ] E x} {u : ∀ x, I → E x} {C : ∀ x, Submodule ℝ (E x)}

theorem table_of_detection (ht : ∀ x, Heat (T x)) [∀ x, FiniteDimensional ℝ (band (T x) 4)]
    (hm : ∀ (n : ℕ) i j, Continuous (fun x => ⟪(T x ^ n) (u x i),u x j⟫_ℝ))
    (hc : ∀ x, cyclic (T x) (u x) ≤ C x)
    (hd : ∀ x, Detects (T x) (Real.exp (-3)) (C x) (u x)) :
    ∃ w : ∀ x, ℕ × I → E x, Table T (Real.exp (-3)) C w := by
  let v (x : X) := orbit (T x) (u x)
  have hv (n : ℕ) (i j : ℕ × I) :
      Continuous (fun x => ⟪(T x ^ n) (v x i),v x j⟫_ℝ) := by
    refine (hm (j.1 + (n + i.1)) i.2 j.2).congr fun x => ?_
    rw [pow_add,pow_add]
    exact (ht x).power_inner j.1 ((T x ^ n) (v x i)) (u x j.2)
  obtain ⟨w,hw⟩ := table (u := v) ht hv (fun x => cyclic_invariant (T x) (u x)) (fun _ => rfl)
  exact ⟨w,hw.gram,hw.cross,hw.shifted,hw.finite,fun x =>
    (hw.kernel x).trans ((hd x).cyclic_kernel (L := 4) (ht x) (hc x) (Real.exp_lt_exp.mpr (by norm_num)))⟩
end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut
