module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition.Continuum

/-! Additivity of both sides of the Ward identity in a single magnetic window. The
contact functional uses its integrated point-splitting limit, allowing overlapping tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

open QFTInfra.CFT

variable {n : ℕ} {f : Fin n → SpinTest 2} {μ : FieldLaw 2} {Δ B : ℝ}
  {T : Insertion} {G : ScalarStressKernel 2 (Fin 2)} {v : Fin 3 → RealTest}

/-- Integrability of all finite magnetic products, furnished by the field limit. -/
def WardMoments (μ : FieldLaw 2) : Prop :=
  ∀ (m : ℕ) (g : Fin m → SpinTest 2),
    Integrable (fun ω : Field 2 => ∏ i, ω (g i)) μ.toMeasure

theorem wardMoments_of_limit {ι : Type} {l : Filter ι} {laws : ι → FieldLaw 2}
    (h : HasFieldLimit l laws μ) : WardMoments μ :=
  fun m g => (h.2 m g).1

theorem compact_tests_update (hf : ∀ i, HasCompactSupport ⇑(f i))
    (i : Fin n) {g : SpinTest 2} (hg : HasCompactSupport ⇑g) :
    ∀ j, HasCompactSupport ⇑(Function.update f i g j) := by
  intro j
  by_cases h : j = i
  · subst j
    simpa using hg
  · simpa only [Function.update_of_ne h] using hf j

theorem magnetic_prod_update (L : Fin n → SpinTest 2 →L[ℝ] ℝ)
    (f : Fin n → SpinTest 2) (i : Fin n) (g : SpinTest 2) :
    (∏ j, L j (Function.update f i g j)) =
      L i g * ∏ j ∈ Finset.univ \ {i}, L j (f j) := by
  simp_rw [Function.apply_update (fun j => ⇑(L j))]
  exact Finset.prod_update_of_mem (Finset.mem_univ _) _ _

theorem WardMoments.add (hm : WardMoments μ) (f : Fin n → SpinTest 2)
    (i : Fin n) (g h : SpinTest 2) :
    mixedMoment μ (Function.update f i (g + h)) =
      mixedMoment μ (Function.update f i g) + mixedMoment μ (Function.update f i h) := by
  unfold mixedMoment
  rw [← integral_add (hm _ _) (hm _ _)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [magnetic_prod_update (fun _ => ω), magnetic_prod_update (fun _ => ω),
    magnetic_prod_update (fun _ => ω), map_add, add_mul]

theorem mixedMoment_update_smul (μ : FieldLaw 2) (f : Fin n → SpinTest 2)
    (i : Fin n) (a : ℝ) (g : SpinTest 2) :
    mixedMoment μ (Function.update f i (a • g)) =
      a * mixedMoment μ (Function.update f i g) := by
  unfold mixedMoment
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [magnetic_prod_update (fun _ => ω), magnetic_prod_update (fun _ => ω),
    map_smul, smul_eq_mul, mul_assoc]

theorem spinTestDensity_update_add (f : Fin n → SpinTest 2) (i : Fin n) (g h : SpinTest 2)
    (F : Point 2 → (Fin n → Fin 2) → Config 2 n → ℝ) (p : Point 2 × Config 2 n) :
    spinTestDensity (Function.update f i (g + h)) F p =
      spinTestDensity (Function.update f i g) F p + spinTestDensity (Function.update f i h) F p := by
  unfold spinTestDensity
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  let a := fun (j : Fin n) (u : SpinTest 2) => u (p.2 j) (l j)
  have hp (u : SpinTest 2) :
      (∏ j, Function.update f i u j (p.2 j) (l j)) =
        a i u * ∏ j ∈ Finset.univ \ {i}, a j (f j) := by
    change (∏ j, a j (Function.update f i u j)) = _
    simp_rw [Function.apply_update a]
    exact Finset.prod_update_of_mem (Finset.mem_univ _) _ _
  rw [hp, hp, hp, show a i (g + h) = a i g + a i h by rfl, add_mul, mul_add]

theorem IsStressInsertion.add_magnetic (hT : IsStressInsertion G Δ B T)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) {A : Point 2 → Tensor} (hA : IsWindow A)
    (i : Fin n) {g h : SpinTest 2} (hg : HasCompactSupport ⇑g) (hh : HasCompactSupport ⇑h) :
    T n (Function.update f i (g + h)) A =
      T n (Function.update f i g) A + T n (Function.update f i h) A := by
  obtain ⟨hi, ht⟩ := hT.limit _ _ (compact_tests_update hf i hg) A hA
  obtain ⟨hi', ht'⟩ := hT.limit _ _ (compact_tests_update hf i hh) A hA
  have hgh : HasCompactSupport ⇑(g + h) := hg.add hh
  apply tendsto_nhds_unique (hT.limit _ _ (compact_tests_update hf i hgh) A hA).2
  refine (ht.add ht').congr' ?_
  filter_upwards [hi, hi'] with r hr hr'
  simp only [spinTestDensity_update_add, integral_add hr hr']

theorem WardMoments.wardResponse_add (hm : WardMoments μ) (Δ : ℝ)
    (v : Fin 3 → RealTest) (f : Fin n → SpinTest 2) (i : Fin n) (g h : SpinTest 2) :
    wardResponse μ Δ v (Function.update f i (g + h)) =
      wardResponse μ Δ v (Function.update f i g) + wardResponse μ Δ v (Function.update f i h) := by
  unfold wardResponse
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp only [Function.update_self, Function.update_idem, map_add, hm.add]
  · simp only [Function.update_of_ne (Ne.symm hij), Function.update_comm hij, hm.add]

/-- The difference whose support on the magnetic collision diagonals is to be excluded. -/
def wardError (μ : FieldLaw 2) (Δ : ℝ) (T : Insertion) (v : Fin 3 → RealTest)
    {n : ℕ} (f : Fin n → SpinTest 2) : ℝ :=
  T n f (strain v) - wardResponse μ Δ v f

theorem wardError_add (hm : WardMoments μ) (hT : IsStressInsertion G Δ B T)
    (hv : ∀ i, HasCompactSupport ⇑(v i)) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (i : Fin n) {g h : SpinTest 2} (hg : HasCompactSupport ⇑g) (hh : HasCompactSupport ⇑h) :
    wardError μ Δ T v (Function.update f i (g + h)) =
      wardError μ Δ T v (Function.update f i g) + wardError μ Δ T v (Function.update f i h) := by
  unfold wardError
  rw [hT.add_magnetic hf (strain_isWindow hv) i hg hh, hm.wardResponse_add, add_sub_add_comm]

theorem compact_tests_sum {ι : Type} {g : ι → SpinTest 2} {s : Finset ι}
    (hg : ∀ j ∈ s, HasCompactSupport ⇑(g j)) :
    HasCompactSupport ⇑(∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact HasCompactSupport.zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hg j (Finset.mem_insert_self _ _)).add (ih fun k hk => hg k (Finset.mem_insert_of_mem hk))

theorem wardError_sum (hm : WardMoments μ) (hT : IsStressInsertion G Δ B T)
    (hv : ∀ i, HasCompactSupport ⇑(v i)) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (i : Fin n) {ι : Type} {g : ι → SpinTest 2} {s : Finset ι}
    (hg : ∀ j ∈ s, HasCompactSupport ⇑(g j)) :
    wardError μ Δ T v (Function.update f i (∑ j ∈ s, g j)) =
      ∑ j ∈ s, wardError μ Δ T v (Function.update f i (g j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : HasCompactSupport ⇑(0 : SpinTest 2) := HasCompactSupport.zero
    have h := wardError_add hm hT hv hf i hz hz
    rw [zero_add] at h
    rw [Finset.sum_empty, Finset.sum_empty]
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  | @insert j s hj ih =>
    have hs : ∀ k ∈ s, HasCompactSupport ⇑(g k) := fun k hk => hg k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      wardError_add hm hT hv hf i (hg j (Finset.mem_insert_self _ _)) (compact_tests_sum hs), ih hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
