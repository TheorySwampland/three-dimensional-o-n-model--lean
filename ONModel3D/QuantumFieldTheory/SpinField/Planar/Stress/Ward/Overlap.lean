module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Window

/-! Removing a magnetic collision diagonal from the Ward error. A partition in
one slot costs at most a constant times the inverse cell volume. In the second slot
only the window near that cell remains. Inducting on overlapping pairs fixes the
other tests before each scale is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

open QFTInfra.CFT

/-- Ward identity for mutually disjoint magnetic supports. The strain may still
meet every magnetic window. -/
def WardSeparated (μ : FieldLaw 2) (Δ : ℝ) (T : Insertion) : Prop :=
  ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
    (Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) →
    ∀ v : Fin 3 → RealTest, (∀ i, HasCompactSupport ⇑(v i)) →
      T n f (strain v) = wardResponse μ Δ v f

/-- A bound of order `o(d³)` for two magnetic windows concentrated in the same ball.
All other slots are fixed first, with no disjointness requirement. -/
def WardThinError (μ : FieldLaw 2) (Δ : ℝ) (T : Insertion) : Prop :=
  ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
    ∀ v : Fin 3 → RealTest, (∀ i, HasCompactSupport ⇑(v i)) →
    ∀ i j : Fin n, i ≠ j → ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ (x : Point 2) (g h : SpinTest 2),
        WardCell d M x g → WardCell d M x h →
          |wardError μ Δ T v (Function.update (Function.update f i g) j h)| ≤ ε * d^3

variable {n : ℕ} {f : Fin n → SpinTest 2} {μ : FieldLaw 2} {Δ B : ℝ}
  {T : Insertion} {G : ScalarStressKernel 2 (Fin 2)} {v : Fin 3 → RealTest}

namespace WardGrid

open Classical in
private def pairs (f : Fin n → SpinTest 2) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧
    ¬ Disjoint (tsupport ⇑(f p.1)) (tsupport ⇑(f p.2))

private theorem mem_pairs {i j : Fin n} :
    (i,j) ∈ pairs f ↔ i ≠ j ∧ ¬ Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)) := by
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem pair_decreases {i j : Fin n} (hij : (i, j) ∈ pairs f)
    {g h : SpinTest 2} (hg : tsupport ⇑g ⊆ tsupport ⇑(f i))
    (hh : tsupport ⇑h ⊆ tsupport ⇑(f j)) (hd : Disjoint (tsupport ⇑g) (tsupport ⇑h)) :
    (pairs (Function.update (Function.update f i g) j h)).card < (pairs f).card := by
  let u := Function.update (Function.update f i g) j h
  have hp (k : Fin n) : tsupport ⇑(u k) ⊆ tsupport ⇑(f k) := by
    by_cases hkj : k = j
    · subst k
      simpa only [u, Function.update_self] using hh
    by_cases hki : k = i
    · subst k
      simpa only [u, Function.update_of_ne hkj, Function.update_self] using hg
    simp only [u, Function.update_of_ne hkj, Function.update_of_ne hki, Set.Subset.rfl]
  refine Finset.card_lt_card ⟨?_, fun hle => ?_⟩
  · rintro ⟨a,b⟩ hab
    obtain ⟨hne, hbad⟩ := mem_pairs.mp hab
    exact mem_pairs.mpr ⟨hne, fun h => hbad (h.mono (hp a) (hp b))⟩
  · have hne := (mem_pairs.mp hij).1
    have hbad := (mem_pairs.mp (hle hij)).2
    simp only [Function.update_of_ne hne, Function.update_self] at hbad
    exact hbad hd

private theorem remove_pair (hm : WardMoments μ) (hT : IsStressInsertion G Δ B T)
    (hthin : WardThinError μ Δ T) (hv : ∀ i, HasCompactSupport ⇑(v i))
    (hf : ∀ i, HasCompactSupport ⇑(f i)) {i j : Fin n} (hij : (i,j) ∈ pairs f)
    (ih : ∀ u : Fin n → SpinTest 2, (∀ a, HasCompactSupport ⇑(u a)) →
      (pairs u).card < (pairs f).card → wardError μ Δ T v u = 0) :
    wardError μ Δ T v f = 0 := by
  have hne := (mem_pairs.mp hij).1
  obtain ⟨C, M, hC, hM, hp⟩ := exists_pair (hf i) (f j)
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add ?_) (abs_nonneg _))
  intro ε hε
  rw [zero_add]
  have ha : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  have hb : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)
  obtain ⟨d, ⟨hd, hd'⟩, he⟩ := ((ha.and hb).and
    (hthin n f hf v hv i j hne M hM (ε/C) (div_pos hε hC))).exists
  obtain ⟨S, u, w, hcard, hsum, hu⟩ := hp d hd hd'.le
  have hdecomp := wardError_sum hm hT hv hf i (g := u) (s := S)
    (fun k _ => (hu k).1.compact)
  rw [hsum, Function.update_eq_self] at hdecomp
  have hpiece (k : Site) :
      |wardError μ Δ T v (Function.update f i (u k))| ≤ ε/C * d^3 := by
    obtain ⟨ha, hb, ha', hb', hsep⟩ := hu k
    have hc := compact_tests_update hf i ha.compact
    have hr : HasCompactSupport ⇑(f j - w k) := (hf j).sub hb.compact
    have hz := ih _ (compact_tests_update hc j hr) (pair_decreases hij ha' hb' hsep)
    have hadd := wardError_add hm hT hv hc j hb.compact hr
    rw [add_sub_cancel, hz, add_zero, ← Function.update_of_ne (Ne.symm hne) (u k) f,
      Function.update_eq_self] at hadd
    rw [hadd]
    exact he _ _ _ ha hb
  rw [hdecomp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ S, ε/C * d^3 := Finset.sum_le_sum fun k _ => hpiece k
    _ = ε/C * (S.card * d^3) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ε/C * C := mul_le_mul_of_nonneg_left hcard (div_pos hε hC).le
    _ = ε := div_mul_cancel₀ _ hC.ne'

private theorem all_tests (hm : WardMoments μ) (hT : IsStressInsertion G Δ B T)
    (hsep : WardSeparated μ Δ T) (hthin : WardThinError μ Δ T)
    (hv : ∀ i, HasCompactSupport ⇑(v i)) (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    wardError μ Δ T v f = 0 := by
  suffices H : ∀ r : ℕ, ∀ u : Fin n → SpinTest 2, (∀ i, HasCompactSupport ⇑(u i)) →
      (pairs u).card = r → wardError μ Δ T v u = 0 from H _ f hf rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro u hu hr
    by_cases h : Pairwise fun i j => Disjoint (tsupport ⇑(u i)) (tsupport ⇑(u j))
    · exact sub_eq_zero.mpr (hsep n u hu h v hv)
    rw [Pairwise] at h
    push Not at h
    obtain ⟨i,j,hij,hbad⟩ := h
    refine remove_pair hm hT hthin hv hu (mem_pairs.mpr ⟨hij,hbad⟩) ?_
    intro u' hu' hlt
    exact ih _ (hlt.trans_eq hr) _ hu' rfl

end WardGrid

/-- A bound smaller than the cell volume rules out every contact term supported
on a magnetic collision diagonal. -/
theorem ward_of_separated_of_thin (hm : WardMoments μ) (hT : IsStressInsertion G Δ B T)
    (hsep : WardSeparated μ Δ T) (hthin : WardThinError μ Δ T) :
    Ward μ Δ T := by
  rw [ward_iff_response]
  intro m f hf v hv
  exact sub_eq_zero.mp (WardGrid.all_tests hm hT hsep hthin hv hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
