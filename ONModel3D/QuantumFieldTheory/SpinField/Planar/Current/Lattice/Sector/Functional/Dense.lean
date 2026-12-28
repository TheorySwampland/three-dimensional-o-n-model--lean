module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Mesh
public import UniqueCFT.Field.AnalyticGeometry

/-!
# Vacuum means of even words vanish nowhere densely

Two equal components close together factor from the other points, and their
mean is a positive power. Adding such pairs one after another gives, for
every list of labels with even counts, one configuration with a nonzero
mean. The kernel is analytic on the connected set of distinct points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation QFTInfra.CFT Filter
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress.Fixed.Construction (integerMesh integerMesh_vanishing)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound (Base)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ}

/-- The mean of the empty word is one. -/
theorem kernel_empty (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (l : Fin 0 → Fin 2) (y : Config 2 0) :
    K 0 l y = 1 := by
  have ht := Stress.Fixed.Construction.spinKernelLimit_of_conformal hν hS h 0 l y
    (Function.injective_of_subsingleton y) integerMesh integerMesh_vanishing
    (fun _ => Fin.elim0) (tendsto_const_nhds.congr fun _ => Subsingleton.elim _ _)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun k => ?_)
  simp [spinMoment]

/-- One more pair of equal components, near the origin. -/
theorem pair_step (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (k : Fin n → Fin 2) {y : Config 2 n}
    (hy : Function.Injective y) (hk : K n k y ≠ 0) (i : Fin 2) :
    ∃ x : Config 2 (n + 2), Function.Injective x ∧ K (n + 2) (Fin.append k ![i, i]) x ≠ 0 := by
  obtain ⟨w, c, hc⟩ := Stress.Fusion.Charge.exists_channel hν hS h
  let b : Point 2 := Pi.single 0 (‖y‖ + 1)
  have hb : ‖b‖ = ‖y‖ + 1 := by
    simp only [b, Pi.norm_single, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  let y' : Config 2 n := fun j => y j + b
  have hy₀ (j : Fin n) : y' j ≠ 0 := by
    intro he
    have hn := congrArg norm (eq_neg_of_add_eq_zero_right he)
    rw [hb, norm_neg] at hn
    linarith only [hn, norm_le_pi_norm y j]
  have hy' : Function.Injective y' := fun a a' ha => hy (add_right_cancel ha)
  have hj : Function.Injective (Fin.cons 0 y' : Config 2 (n + 1)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨j, hj⟩ => hy₀ j hj, hy'⟩
  let p : Point 2 := Pi.single 0 1
  have hp : (0 : Point 2) ≠ p := by
    intro he
    have h₀ := congrFun he 0
    simp [p] at h₀
  have hi : Function.Injective ![(0 : Point 2), p] := by
    intro a a' ha
    fin_cases a <;> fin_cases a' <;> simp_all [eq_comm]
  have h₂ : K 2 ![i, i] ![0, p] ≠ 0 := by
    have hv := (h.normalization i i 0 p hp).trans (ite_eq_left rfl)
    exact ne_of_eq_of_ne hv
      (Real.rpow_pos_of_pos (Stress.Geometry.radius_pos (sub_ne_zero.mpr hp)) _).ne'
  have h₃ : K n k y' ≠ 0 := by
    rwa [show K n k y' = K n k y from kernel_translate h.primary k hy b]
  have ht := Stress.Fusion.Odd.Product.cluster hc h.primary (by linarith [h.lower]) ![i, i] k
    even_two hi hj
  obtain ⟨s, hs, hs'⟩ := ((ht.eventually_ne (mul_ne_zero h₂ h₃)).and
    (Stress.Fusion.Odd.distinct_word hi hj)).exists
  exact ⟨_, hs', right_ne_zero_of_mul hs⟩

/-- Some configuration with prescribed even labels has a nonzero mean. -/
theorem exists_nonzero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (N : ℕ) :
    ∀ L : Multiset (Fin 2), Multiset.card L = N → (∀ j, Even (L.count j)) →
      ∃ (n : ℕ) (l : Fin n → Fin 2) (y : Config 2 n), Finset.univ.val.map l = L ∧
        Function.Injective y ∧ K n l y ≠ 0 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro L hL he
    rcases L.empty_or_exists_mem with h₀ | ⟨i, hi⟩
    · refine ⟨0, Fin.elim0, Fin.elim0, h₀ ▸ rfl, Function.injective_of_subsingleton _, ?_⟩
      rw [kernel_empty hν hS h]
      exact one_ne_zero
    have h₂ : 2 ≤ L.count i := by
      have hp := Multiset.count_pos.mpr hi
      obtain ⟨a, ha⟩ := he i
      omega
    obtain ⟨L', hL'⟩ := Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp h₂)
    have hcard : Multiset.card L' + 2 = N := by
      rw [← hL, hL', Multiset.card_add, Multiset.card_replicate, add_comm]
    have he' (j : Fin 2) : Even (L'.count j) := by
      have hj := he j
      rw [hL', Multiset.count_add, Multiset.count_replicate] at hj
      by_cases hij : i = j
      · rw [ite_eq_left hij] at hj
        exact (Nat.even_add.mp hj).mp even_two
      · rwa [ite_eq_right hij, zero_add] at hj
    obtain ⟨n, k, y, hk, hy, hne⟩ := ih (Multiset.card L') (by omega) L' rfl he'
    obtain ⟨x, hx, hx'⟩ := pair_step hν hS h k hy hne i
    refine ⟨n + 2, Fin.append k ![i, i], x, ?_, hx, hx'⟩
    rw [hL', ← hk, Fin.univ_val_map, Fin.univ_val_map, List.ofFn_fin_append, ← Multiset.coe_add,
      add_comm]
    rfl

theorem mean_dense (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (l : Fin n → Fin 2)
    (he : ∀ j, Even (color j (word (.inl ∘ l) 0))) {y : Config 2 n}
    (hy : Function.Injective y) {U : Set (Config 2 n)} (hU : U ∈ 𝓝 y) :
    ∃ x ∈ U, Function.Injective x ∧ mean K (word (.inl ∘ l) x) ≠ 0 := by
  have hK := symmetric hν hS h
  have hc (j : Fin 2) : Even ((Finset.univ.val.map l).count j) := by
    have hj := he j
    rw [color_word] at hj
    rw [Multiset.count_map]
    simpa only [Finset.card_def, Finset.filter_val, eq_comm] using hj
  obtain ⟨m, l', y', hl, hy', hne⟩ := exists_nonzero hν hS h _ _ rfl hc
  have hm : m = n := by simpa using congrArg Multiset.card hl
  subst hm
  obtain ⟨e, he'⟩ := exists_perm hl
  have hne' : K m l (y' ∘ e.symm) ≠ 0 := by
    have hs := hK m l (y' ∘ e.symm) e (hy'.comp e.symm.injective)
    have hp : (y' ∘ e.symm) ∘ e = y' := funext fun i => congrArg y' (e.symm_apply_apply i)
    exact ne_of_eq_of_ne (hs.symm.trans (congrArg₂ (K m) he'.symm hp)) hne
  by_contra! hz
  have hloc : K m l =ᶠ[𝓝 y] 0 := by
    filter_upwards [hU, (Stress.Fixed.Construction.isOpen_injective_config m).mem_nhds hy]
      with x hx hi
    rw [← mean_word hK l hi]
    exact hz x hx hi
  exact hne' (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun x hx => h.analytic m l x hx) (UniqueCFT.isPreconnected_distinct_config m) hy hloc
    (hy'.comp e.symm.injective))

/-- The vacuum means of the conformal scaling limit center the words. -/
theorem mean_of_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : Mean (mean K) where
  shift w x hw hs := by
    obtain ⟨n, l, y, rfl⟩ := exists_word hw
    have hy := (word_separated _ _).mp hs
    rw [shift_word, mean_word (symmetric hν hS h) l hy,
      mean_word (symmetric hν hS h) l fun a b hab => hy (add_right_cancel hab)]
    exact kernel_translate h.primary l hy x
  flip w hw hs := by
    obtain ⟨n, l, y, rfl⟩ := exists_word hw
    have hy := (word_separated _ _).mp hs
    rw [flip_word, mean_word (symmetric hν hS h) l hy]
    exact (mean_word (symmetric hν hS h) l (mirror_injective.comp hy)).trans
      (kernel_mirror h.primary l hy)
  odd w j hw hs hj := by
    obtain ⟨n, l, y, rfl⟩ := exists_word hw
    have hy := (word_separated _ _).mp hs
    rw [mean_word (symmetric hν hS h) l hy]
    exact kernel_color h l hy j (by rwa [← color_word l y])
  pair i p r hp := mean_pair (symmetric hν hS h) h.normalization i hp
  dense _ l he _ hy _ hU := mean_dense hν hS h l he hy hU

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional
end
