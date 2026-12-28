module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate.Off
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate.Trace

/-! The two-point difference on a compact test only sees its integral
along the diagonal. Unit variance at the common probe removes this last
coefficient. Higher orders follow by removing one coincidence at a time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open OSReconstruction
open scoped Topology

variable {μ η : FieldLaw 2} {M N : MomentFamily 2} {p : RealTest} {n : ℕ}

private theorem eq_of_exterior (l : Fin n → Fin 2) (i j : Fin n) (f : QFTInfra.Foundation.Test 2 n)
    (he : ∀ s, M n l (f - pairCut s i j f) = N n l (f - pairCut s i j f))
    (ht : Tendsto (fun s => cutDiff M N l i j s f) atTop (𝓝 0)) :
    M n l f = N n l f := by
  have he' (s) : cutDiff M N l i j s f = M n l f - N n l f := by
    have hh := he s
    rw [map_sub, map_sub] at hh
    rw [cutDiff_apply]
    linear_combination -hh
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (ht.congr he'))

private theorem eq_of_contact (l : Fin n → Fin 2)
    (hs : ∀ f : QFTInfra.Foundation.Test 2 n,
      Disjoint (tsupport ⇑f) (coincidenceLocus 2 n) → M n l f = N n l f)
    (ht : ∀ i j : Fin n, i ≠ j → ∀ f : QFTInfra.Foundation.Test 2 n,
      Tendsto (fun s => cutDiff M N l i j s f) atTop (𝓝 0))
    (f : QFTInfra.Foundation.Test 2 n) : M n l f = N n l f := by
  have aux (A : Finset (Fin n × Fin n)) (hA : ∀ p ∈ A, p.1 ≠ p.2)
      (t : QFTInfra.Foundation.Test 2 n)
      (hh : ∀ x ∈ tsupport ⇑t, ∀ i j, i ≠ j → x i = x j → (i, j) ∈ A) :
      M n l t = N n l t := by
    induction A using Finset.induction_on generalizing t with
    | empty =>
      apply hs t
      rw [Set.disjoint_left]
      rintro x hx ⟨i, j, hij, he⟩
      exact Finset.notMem_empty _ (hh x hx i j hij he)
    | @insert p A _ ih =>
      have hij := hA p (Finset.mem_insert_self _ _)
      refine eq_of_exterior l p.1 p.2 t (fun s => ?_) (ht p.1 p.2 hij t)
      apply ih (fun q hq => hA q (Finset.mem_insert_of_mem hq))
      intro x hx i j hij' he
      have hsub := pairCut_exterior_subset s p.1 p.2 t
      rcases Finset.mem_insert.mp (hh x (hsub hx) i j hij' he) with h | h
      · subst p
        exact (pairCut_exterior_ne s i j t hx he).elim
      · exact h
  exact aux (Finset.univ.filter fun p => p.1 ≠ p.2)
    (fun _ h => (Finset.mem_filter.mp h).2) f fun _ _ _ _ hij _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩

/-- At order two, a possible contact mass is fixed by one nonzero probe.
In particular the argument allows different box normalizations. -/
theorem two (hm : RepresentsMoments μ M) (hn : RepresentsMoments η N)
    (hm' : FromMesh M) (hn' : FromMesh N) (hp : p ≠ 0)
    (hm₁ : (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure) = 1)
    (hn₁ : (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂η.toMeasure) = 1)
    (he : ∀ i, read i μ = read i η) (l : Fin 2 → Fin 2) (f : QFTInfra.Foundation.Test 2 2) :
    M 2 l f = N 2 l f := by
  rw [hm'.color l f, hn'.color l f]
  refine if_congr Iff.rfl (pair_eq hm hn hp hm₁ hn₁ ?_ f) rfl
  intro g hg hz
  have ht := (hm'.trace_zero (fun _ => 0) hg hz).sub (hn'.trace_zero (fun _ => 0) hg hz)
  rw [sub_zero] at ht
  refine eq_of_exterior _ 0 1 g (fun s => ?_) ht
  have hsub := pairCut_exterior_subset s 0 1 g
  apply off hm hn he _ _ _ (hg.of_isClosed_subset (isClosed_tsupport _) hsub)
  rw [Set.disjoint_left]
  rintro x hx ⟨i, j, hij, h⟩
  have hne := pairCut_exterior_ne s 0 1 g hx
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact hne h
  · exact hne h.symm
  · exact hij rfl

/-- Off-diagonal observations and a shared variance normalization determine
all joint moment distributions on the entire Schwartz space. -/
theorem moments (hm : RepresentsMoments μ M) (hn : RepresentsMoments η N)
    (hm' : FromMesh M) (hn' : FromMesh N) (hp : p ≠ 0)
    (hm₁ : (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure) = 1)
    (hn₁ : (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂η.toMeasure) = 1)
    (he : ∀ i, read i μ = read i η) : M = N := by
  have h₂ := two hm hn hm' hn' hp hm₁ hn₁ he
  suffices ∀ k (l : Fin k → Fin 2) (f : QFTInfra.Foundation.Test 2 k), M k l f = N k l f from
    funext fun k => funext fun l => ContinuousLinearMap.ext (this k l)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro l f
    refine eq_of_contact l (fun t hs => off_flat hm hn he k l t
      (VanishesToInfiniteOrderOnCoincidence_of_tsupport_disjoint t hs)) ?_ f
    intro i j hij t
    have hk : 2 ≤ k := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact contact hm' hn' h₂ (ih m (by omega)) l hij t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate
