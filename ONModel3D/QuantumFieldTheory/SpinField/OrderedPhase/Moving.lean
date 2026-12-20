module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.MovingBound

/-! Convergence on moving Schwartz tests, replacing the tests one at a
time. A change in one factor leaves a product of all the other readings,
so the same argument works at every order, including zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {v : SpinSpace N} {R : ℕ → Scale}

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

private theorem mixedMoment_sub_one (ν : ProbabilityMeasure (SpinConfiguration N))
    (v : SpinSpace N) (r : Scale) {n : ℕ} (a b : Fin n → SpinTest N)
    (i : Fin n) (hab : ∀ k, k ≠ i → a k = b k) :
    mixedMoment (ν.map (fluctuation v r)) a - mixedMoment (ν.map (fluctuation v r)) b =
      ∫ σ, fluctuation v r σ (a i - b i) *
        ∏ k ∈ Finset.univ.erase i, fluctuation v r σ (b k) ∂ν.toMeasure := by
  have hI (c : Fin n → SpinTest N) :
      Integrable (fun σ => ∏ k, fluctuation v r σ (c k)) ν.toMeasure :=
    ((continuous_product c).comp (continuous_fluctuation v r)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [mixedMoment_fluctuation,mixedMoment_fluctuation,← integral_sub (hI a) (hI b)]
  apply integral_congr_ae
  filter_upwards with σ
  have hp : (∏ k ∈ Finset.univ.erase i, fluctuation v r σ (a k)) =
      ∏ k ∈ Finset.univ.erase i, fluctuation v r σ (b k) :=
    Finset.prod_congr rfl fun k hk => congrArg (fluctuation v r σ) (hab k (Finset.mem_erase.mp hk).1)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => fluctuation v r σ (b k)) (Finset.mem_univ i),hp,
    map_sub,sub_mul]

theorem tendsto_mixedMoment_moving (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hv : magnetization ν = v) (hR : Tendsto R atTop atTop) {μ : FieldLaw N}
    (hl : HasFieldLimit atTop (fun j => ν.map (fluctuation v (R j))) μ)
    {n : ℕ} {f : ℕ → Fin n → SpinTest N} {g : Fin n → SpinTest N}
    (hf : ∀ i, Tendsto (fun j => f j i) atTop (𝓝 (g i))) :
    Tendsto (fun j => mixedMoment (ν.map (fluctuation v (R j))) (f j))
      atTop (𝓝 (mixedMoment μ g)) := by
  let A (s : Finset (Fin n)) (j : ℕ) (i : Fin n) := if i ∈ s then f j i else g i
  have hA (s : Finset (Fin n)) (i : Fin n) :
      Tendsto (fun j => A s j i) atTop (𝓝 (g i)) := by
    by_cases hi : i ∈ s
    · simpa only [A,ite_eq_left hi] using hf i
    · simp only [A,ite_eq_right hi]
      exact tendsto_const_nhds
  have h (s : Finset (Fin n)) :
      Tendsto (fun j => mixedMoment (ν.map (fluctuation v (R j))) (A s j))
        atTop (𝓝 (mixedMoment μ g)) := by
    induction s using Finset.induction_on with
    | empty => simpa [A] using (hl.2 n g).2.2
    | @insert i s hi ih =>
      have hd : Tendsto (fun j => f j i - g i) atTop (𝓝 0) := by
        simpa only [sub_self] using (hf i).sub_const (g i)
      have ht := (tendsto_fluctuation_mul_prod_zero he hβ hv hR hd (hA s)
        (Finset.univ.erase i)).add ih
      rw [zero_add] at ht
      refine ht.congr fun j => ?_
      have hab (k : Fin n) (hk : k ≠ i) : A (insert i s) j k = A s j k := by
        simp [A,hk]
      have hd' : A (insert i s) j i - A s j i = f j i - g i := by simp [A,hi]
      have hu := mixedMoment_sub_one ν v (R j) _ _ i hab
      rw [hd'] at hu
      exact (sub_eq_iff_eq_add.mp hu).symm
  simpa [A] using h Finset.univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
