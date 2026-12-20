module

public import ONModel3D.StatisticalMechanics.LayerChain.Stack
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Adjacent rows in a cube read every core bond. Their joint laws
therefore determine its expected core energy, as used in
center-plane/short.md, lines 7–20. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open MeasureTheory PhaseDiagram PhaseDiagram.Pressure
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ρ : ProbabilityMeasure (SpinConfiguration N)}

def face (k : Fin 3) (R : ℕ) : Finset Site :=
  (box R).filter (fun x => x k = 0)

def cubeStack (k : Fin 3) (R : ℕ) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hz : IsGibbsState 0 ρ) : Stack N where
  k := k
  bottom := -(R : ℤ)
  B := face k R
  flat _ hx := (Finset.mem_filter.mp hx).2
  β := β
  μ := μ
  stationary := ht
  gibbs := hg
  ρ := ρ
  zero := hz

theorem row_site_mem (k : Fin 3) (R : ℕ) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hz : IsGibbsState 0 ρ) {i : ℕ} (hi : i ≤ 2 * R)
    (x : ↥(cubeStack k R ht hg hz).B) :
    x.val + (cubeStack k R ht hg hz).offset i ∈ box R := by
  obtain ⟨hx, h0⟩ := Finset.mem_filter.mp (show x.val ∈ face k R from x.property)
  rw [box_mem_iff] at hx ⊢
  intro d
  by_cases hd : d = k
  · subst d
    simp only [Pi.add_apply, Stack.offset, cubeStack, Pi.single_eq_same, h0, zero_add]
    omega
  · simpa only [Pi.add_apply, Stack.offset, cubeStack, Pi.single_eq_of_ne hd, add_zero]
      using hx d

theorem exists_row_site (k : Fin 3) (R : ℕ) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hz : IsGibbsState 0 ρ) {i : ℕ} {x : Site}
    (hx : x ∈ box R) (hi : x k = -(R : ℤ) + i) :
    ∃ u : ↥(cubeStack k R ht hg hz).B, u.val + (cubeStack k R ht hg hz).offset i = x := by
  let z := x - (cubeStack k R ht hg hz).offset i
  have hk : z k = 0 := by simp [z, Stack.offset, cubeStack, hi]
  have hb : z ∈ box R := by
    rw [box_mem_iff] at hx ⊢
    intro d
    by_cases hd : d = k
    · subst d
      rw [hk]
      omega
    · simpa only [z, Pi.sub_apply, Stack.offset, cubeStack, Pi.single_eq_of_ne hd, sub_zero]
        using hx d
  exact ⟨⟨z, Finset.mem_filter.mpr ⟨hb, hk⟩⟩, sub_add_cancel _ _⟩

private theorem row_test (k : Fin 3) (R : ℕ) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hz : IsGibbsState 0 ρ) {i : ℕ} {x : Site}
    (hx : x ∈ box R) (hi : x k = -(R : ℤ) + i ∨ x k = -(R : ℤ) + (i + 1 : ℕ)) :
    let D := cubeStack k R ht hg hz
    ∃ G : C(D.Row × D.Row, Spin N), ∀ σ, G (D.row i σ, D.row (i + 1) σ) = σ x := by
  rcases hi with hi | hi
  · obtain ⟨u, hu⟩ := exists_row_site k R ht hg hz hx hi
    exact ⟨⟨fun p => p.1 u, (continuous_apply u).comp continuous_fst⟩, fun σ => congrArg σ hu⟩
  · obtain ⟨u, hu⟩ := exists_row_site k R ht hg hz hx hi
    exact ⟨⟨fun p => p.2 u, (continuous_apply u).comp continuous_snd⟩, fun σ => congrArg σ hu⟩

theorem integral_energy_core_of_pairs (k : Fin 3) (r : ℕ) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hz : IsGibbsState 0 ρ)
    (ν : ProbabilityMeasure (SpinConfiguration N))
    (hpair : let D := cubeStack k (r + 1) ht hg hz
      ∀ i < 2 * (r + 1), ∀ F : C(D.Row × D.Row, ℝ),
        (∫ σ, F (D.row i σ, D.row (i + 1) σ) ∂ν.toMeasure) =
          ∫ σ, F (D.row i σ, D.row (i + 1) σ) ∂μ.toMeasure) :
    (∫ σ, energy N (core r) σ ∂ν.toMeasure) = ∫ σ, energy N (core r) σ ∂μ.toMeasure := by
  change readings ν (energy N (core r)) = readings μ (energy N (core r))
  rw [readings_energy, readings_energy]
  apply Finset.sum_congr rfl
  intro e he
  let D := cubeStack k (r + 1) ht hg hz
  have hx : e.1 ∈ box r := (Finset.mem_product.mp he).1
  have hlevel := (box_mem_iff _ _).mp hx k
  let i := (e.1 k + (r + 1 : ℕ)).toNat
  have hi : i < 2 * (r + 1) := by unfold i; omega
  have hxk : e.1 k = -((r + 1 : ℕ) : ℤ) + i := by unfold i; omega
  have hy : target e ∈ box (r + 1) := (step_mem_box_succ hx e.2).1
  have hyk : target e k = -((r + 1 : ℕ) : ℤ) + i ∨
      target e k = -((r + 1 : ℕ) : ℤ) + (i + 1 : ℕ) := by
    simp only [target, Pi.add_apply, Pi.single_apply]
    split <;> omega
  obtain ⟨G, hG⟩ := row_test k (r + 1) ht hg hz (i := i) (box_succ r hx) (.inl hxk)
  obtain ⟨H, hH⟩ := row_test k (r + 1) ht hg hz (i := i) hy hyk
  let F : C(D.Row × D.Row, ℝ) := ⟨fun p => ⟪(G p).val, (H p).val⟫_ℝ,
    (continuous_subtypeVal.comp G.continuous).inner (continuous_subtypeVal.comp H.continuous)⟩
  have hf (σ) : F (D.row i σ, D.row (i + 1) σ) = bondValue N e σ := by
    change ⟪(G _).val, (H _).val⟫_ℝ = _
    rw [hG, hH, bondValue_apply]
  have hp := hpair i hi F
  change (∫ σ, F (D.row i σ, D.row (i + 1) σ) ∂ν.toMeasure) =
      ∫ σ, F (D.row i σ, D.row (i + 1) σ) ∂μ.toMeasure at hp
  simp_rw [hf] at hp
  exact hp

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
end
