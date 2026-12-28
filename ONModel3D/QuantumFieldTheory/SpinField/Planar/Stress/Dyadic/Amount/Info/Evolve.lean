module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Reach

/-!
# Agreement and reach of block explorations
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe

open MeasureTheory Critical NonGaussian Filter
open Gap.Report (Test)

variable {Ω : Type} [MeasurableSpace Ω] {V₀ O A U V : Finset Site}
    {P : World Ω V₀} {F : Forest O} {n : ℕ} {x y z w : Ω} {o : ↥O} {v : Site}

structure State (P : World Ω V₀) (A : Finset Site) (n : ℕ)
    (V : Finset Site) (x y : Ω) (F : Forest O) : Prop where
  subset : V ⊆ V₀
  target : A ⊆ V
  stable : ∀ o, Stable P n V x y (F o)
  agree : ∀ j ∈ V₀, j ∉ V → (∀ o, j ∉ (F o).marks) → P.agree j x y

theorem Guard.start (h : Guard V₀ O A n) (P : World Ω V₀) (x y : Ω) :
    State P A n V₀ x y (Forest.seed O) :=
  ⟨Finset.Subset.refl _,h.inside,fun o => stable_seed P n x y
    (fun ho => Finset.disjoint_left.mp h.disjoint ho o.property),
    fun _ hj hn => (hn hj).elim⟩

theorem State.known (h : State P A n V x y F) (hg : Guard V₀ O A n)
    (hv : v ∈ V) (hc : F.clear v) :
    ∀ u ∉ V, ‖u-v‖ ≤ 3 → P.agree u x y := by
  intro u hu hd
  have hm (o) : u ∉ (F o).marks := by
    intro hm
    exact (hc o u hm).not_ge ((norm_sub_rev _ _).trans_le hd)
  by_cases hi : u ∈ V₀
  · exact h.agree u hi hu hm
  · have ho := hg.shell v (h.subset hv) u hi (by linarith)
    exact (hm ⟨u,ho⟩ (F ⟨u,ho⟩).origin).elim

theorem State.remote (h : State P A n V x y F) (hg : Guard V₀ O A n)
    (hv : v ∈ A) (o : ↥O) (j : Site) (hj : j ∈ (F o).marks) : 4 < ‖v-j‖ := by
  have hd : ((F o).seen.card : ℝ) ≤ n := by exact_mod_cast (h.stable o).depth
  have he := norm_sub_le_norm_sub_add_norm_sub v j o.val
  linarith [hg.distant v hv o o.property,(F o).reach j hj]

theorem State.unaffected (hg : Guard V₀ O A n)
    (h : State P A n V x y F) (hl : (F o).seen.card < n) (hv : (F o).Near v)
    (hd : ∀ u ∈ V, u ∉ U → u ∈ patch v) : A ⊆ U := by
  intro u hu
  by_contra hn
  have hb := mem_patch.mp (hd u (h.target hu) hn)
  have ht := (F o).near_reach hv
  have hl' : ((F o).seen.card : ℝ) + 1 ≤ n := by
    exact_mod_cast (show (F o).seen.card + 1 ≤ n from hl)
  linarith [hg.distant u hu o o.property,norm_sub_le_norm_sub_add_norm_sub u v o.val]

theorem State.advance (h : State P A n V x y F) (hg : Guard V₀ O A n)
    (hl : (F o).seen.card < n) (hv : v ∈ V) (ha : (F o).Near v) {M : Finset Site}
    (hm : M ⊆ patch v) (hu : U ⊆ V) (ho : v ∉ U) (hd : Disjoint U M)
    (hz : P.toBlocks.fixed V z x) (hw : P.toBlocks.fixed V w y)
    (removed : ∀ u ∈ V, u ∉ U → u ∈ patch v)
    (same : ∀ u ∈ V, u ∉ U → u ∉ M → P.agree u z w)
    {t : ℝ} (ht : ∀ a b, P.toBlocks.fixed U a z → P.toBlocks.fixed U b w →
      t ≤ P.score v a + P.score v b) :
    State P A n U z w (Function.update F o
      ((F o).advance ha ((h.stable o).fresh v hv) M hm t)) := by
  let T := (F o).advance ha ((h.stable o).fresh v hv) M hm t
  refine ⟨hu.trans h.subset,h.unaffected hg hl ha removed,?_,?_⟩
  · intro j
    by_cases he : j = o
    · subst j
      rw [Function.update_self]
      exact (h.stable o).advance hl hv ha hm hu ho hd hz hw ht
    · rw [Function.update_of_ne he]
      exact (h.stable j).restrict hu hz hw
  · intro j hj hn hfree
    have he : j ∉ T.marks := by simpa only [Function.update_self] using hfree o
    have hjm : j ∉ M := fun hM => he (Finset.mem_union_right _ hM)
    by_cases hv' : j ∈ V
    · exact same j hv' hn hjm
    have hprev : ∀ a, j ∉ (F a).marks := by
      intro a
      by_cases h₀ : a = o
      · subst a
        exact fun hM => he (Finset.mem_union_left _ hM)
      · simpa only [Function.update_of_ne h₀] using hfree a
    exact (P.equiv j).trans (hz j hv')
      ((P.equiv j).trans (h.agree j hj hv' hprev) ((P.equiv j).symm (hw j hv')))

/-- If no center is available, the unmarked component has a common
boundary. The agreement is used on the whole component at once. -/
theorem State.stalled (h : State P A n V x y F) (hg : Guard V₀ O A n)
    (hn : ¬∃ o v, F.candidate V o v) {f : Ω → ℝ} {C : ℝ}
    (hf : Test f C) (ha : P.toBlocks.uses A f) :
    P.mean V x f = P.mean V y f := by
  classical
  let U := V.filter F.clear
  have hU : U ⊆ V := Finset.filter_subset _ _
  have ht : A ⊆ U := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨h.target hu, fun j w hw => ?_⟩
    exact lt_trans (by norm_num) (h.remote hg hu j w hw)
  have hu : P.toBlocks.uses U f := fun z w he => ha z w (fun j hj => he j (ht hj))
  have hb : ∀ j ∉ U, (∃ v ∈ U, ‖j-v‖ ≤ 1) → j ∉ V ∧ P.agree j x y := by
    rintro j hj ⟨v,hv,hd⟩
    obtain ⟨hv,hc⟩ := Finset.mem_filter.mp hv
    have hm : F.clear j := by
      intro o m he
      have hp : 4 < ‖v-m‖ :=
        lt_of_not_ge fun hle => hn ⟨o,v,hv,hc,m,he,hle⟩
      rw [norm_sub_rev] at hd
      linarith [norm_sub_le_norm_sub_add_norm_sub v j m]
    have ho : j ∉ V := fun he => hj (Finset.mem_filter.mpr ⟨he,hm⟩)
    exact ⟨ho,h.known hg hv hc j ho (by linarith)⟩
  have he {a z : Ω} (hz : P.toBlocks.fixed V z a) :
      P.mean U z f = P.mean U a f :=
    P.boundary (fun u h₁ h₂ => hz u (hb u h₁ h₂).1) hf hu
  have hh (a : Ω) : P.mean V a f = P.mean U a f := by
    unfold World.mean
    rw [← P.tower hU a hf]
    refine (integral_congr_ae ((P.stay V a).mono fun z hz =>
      show P.mean U z f = P.mean U a f from he hz)).trans ?_
    rw [integral_const,probReal_univ,one_smul]
    rfl
  rw [hh,hh]
  exact P.boundary (fun u h₁ h₂ => (hb u h₁ h₂).2) hf hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe
end
