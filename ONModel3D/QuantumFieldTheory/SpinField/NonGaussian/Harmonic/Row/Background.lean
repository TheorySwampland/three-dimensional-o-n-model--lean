module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row.Increment

/-! Simultaneous induction for the diagonal lower bound and all off-diagonal upper bounds. The returning walks bound the entire diagonal deficit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row

open MeasureTheory Dipole Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {u v x y : Site}
  {P : XY.Charge Site} {V : ι → ι → ℝ} {S T : Finset ι} {i j k : ι}
  {U B : ℝ}
variable {b a : ι → Site}

theorem Controlled.preserve (h : Controlled ν b a V U B S)
    (e : Input ν b a V U B) (hk : k ∉ S) (hi : i ∉ insert k S) :
    U * (1-paths V (insert k S) i i) * corr ν (background b a (insert k S)) ≤
      leg ν (background b a (insert k S)) (b i) (a i) := by
  have hn : i ≠ k := fun he => hi (Finset.mem_insert.mpr (.inl he))
  have hm : i ∉ S := fun he => hi (Finset.mem_insert.mpr (.inr he))
  have ha := h.error e hk hn hn (x := b i) (y := a i) (.inl rfl) (.inl rfl)
  simp only [show factor U B S i = 1 from ite_eq_right hm,mul_one] at ha
  have hp := h.extend e hk
  rw [background_insert hk] at hp ⊢
  have ht := mul_le_mul_of_nonneg_left (h.diagonal i hm) hp.le
  have he := ht.trans (lower e.free (background b a S) (b k) (a k) (b i) (a i))
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (e.small.via hk i i) e.ordinary.le) hp.le) h.pos.le
  apply le_of_mul_le_mul_right _ h.pos
  change 0 < leg ν (background b a S) (b k) (a k) at hp
  change _ * leg ν (background b a S) (b k) (a k) * _ ≤ _
  change leg ν (background b a S) (b k) (a k) * _ ≤ _ at he
  change _ * leg ν (background b a S) (b k) (a k) * _ ≤
    _ * leg ν (background b a S) (b k) (a k) * _ at hv
  linarith only [ha,he,hv]

theorem Controlled.next (h : Controlled ν b a V U B S)
    (e : Input ν b a V U B) (hk : k ∉ S) (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j)
    (hx : allowed b a (insert k S) i x) (hy : allowed a b (insert k S) j y) :
    leg ν (background b a (insert k S)) x y ≤
      U * factor U B (insert k S) i * factor U B (insert k S) j *
        paths V (insert k S) i j * corr ν (background b a (insert k S)) := by
  rw [factor_insert _ _ hi,factor_insert _ _ hj]
  refine (h.move e hk hi hj (hx.mono (Finset.subset_insert ..))
    (hy.mono (Finset.subset_insert ..)) hij).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (e.small.via hk i j)
    (mul_nonneg (mul_nonneg e.ordinary.le (factor_nonneg e.ordinary e.charge ..))
      (factor_nonneg e.ordinary e.charge ..))) (h.extend e hk).le

theorem Input.bound (e : Input ν b a V U B) (S : Finset ι) :
    Controlled ν b a V U B S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    refine ⟨?_,?_,?_⟩
    · rcases S.eq_empty_or_nonempty with rfl | ⟨k,hk⟩
      · simp [background]
      have hh := (ih _ (Finset.erase_ssubset hk)).extend e (Finset.notMem_erase k S)
      rwa [Finset.insert_erase hk] at hh
    · intro i hi
      rcases S.eq_empty_or_nonempty with rfl | ⟨k,hk⟩
      · simp only [background,Finset.prod_empty,corr_one,mul_one,leg,one_mul,
          corr_dipole e.free,e.diagonal]
        exact mul_le_of_le_one_right e.ordinary.le
          (sub_le_self _ (e.small.paths_nonneg ..))
      have hh := (ih _ (Finset.erase_ssubset hk)).preserve e (Finset.notMem_erase k S)
        (i := i) (by rwa [Finset.insert_erase hk])
      rwa [Finset.insert_erase hk] at hh
    intro i j hij x y hx hy
    by_cases hs : S ⊆ {i,j}
    · refine (e.local_bound i j hij S hs x y hx hy).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (e.small.le_paths S i j)
        (mul_nonneg (mul_nonneg e.ordinary.le (factor_nonneg e.ordinary e.charge ..))
          (factor_nonneg e.ordinary e.charge ..))) (corr_nonneg e.free _)
    obtain ⟨k,hk,hki⟩ := Finset.not_subset.mp hs
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hki
    have hh := (ih _ (Finset.erase_ssubset hk)).next e (Finset.notMem_erase k S)
      (Ne.symm hki.1) (Ne.symm hki.2) hij (x := x) (y := y)
      (by rwa [Finset.insert_erase hk]) (by rwa [Finset.insert_erase hk])
    rwa [Finset.insert_erase hk] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row
end
