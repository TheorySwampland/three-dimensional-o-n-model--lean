module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row.Background

/-! Reduce the local input to correlations between the two original clusters. The two-dipole denominator follows from the reverse exchange with empty background. -/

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

def shortLeg (b a : ι → Site) (i : ι) := evaluation (b i) / evaluation (a i)

structure Pair (ν : ProbabilityMeasure (SpinConfiguration 2))
    (b a : ι → Site) (V : ι → ι → ℝ) (U B : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  small : Small V
  ordinary : 0 < U
  charge : 0 < B
  diagonal : ∀ i, twoPoint ν (b i - a i) = U
  bare : ∀ i j, i ≠ j → ∀ x y, (x = b i ∨ x = a i) → (y = a j ∨ y = b j) →
    twoPoint ν (x-y) ≤ U * V i j
  first : ∀ i j, i ≠ j → ∀ y, (y = a j ∨ y = b j) →
    leg ν (shortLeg b a i) (b i) y ≤ U * B * V i j
  second : ∀ i j, i ≠ j → ∀ x, (x = b i ∨ x = a i) →
    leg ν (shortLeg b a j) x (a j) ≤ U * B * V i j
  both : ∀ i j, i ≠ j →
    leg ν (shortLeg b a i * shortLeg b a j) (b i) (a j) ≤ U * B^2 * V i j / 2

omit [Fintype ι] [DecidableEq ι] in
theorem allowed.either (h : allowed b a S i x) : x = b i ∨ x = a i :=
  h.imp_right And.right

omit [Fintype ι] [DecidableEq ι] in
theorem allowed.unique (h : allowed b a S i x) (hi : i ∈ S) : x = b i :=
  h.elim id fun h => (h.1 hi).elim

omit [Fintype ι] [DecidableEq ι] in
theorem single (b a : ι → Site) (i : ι) :
    background b a {i} = shortLeg b a i := by simp [background,shortLeg]

omit [Fintype ι] in
theorem double (b a : ι → Site) (h : i ≠ j) :
    background b a {i,j} = shortLeg b a i * shortLeg b a j := by
  simp [background,shortLeg,h,div_mul_div_comm]

omit [DecidableEq ι] in
theorem Pair.mass (h : Pair ν b a V U B) (i : ι) : corr ν (shortLeg b a i) = U :=
  (corr_dipole h.free _ _).trans (h.diagonal _)

omit [DecidableEq ι] in
theorem Pair.denominator (h : Pair ν b a V U B) (hne : i ≠ j) :
    U^2 / 2 ≤ corr ν (shortLeg b a i * shortLeg b a j) := by
  have ht := lower h.free 1 (b i) (a i) (b j) (a j)
  simp only [leg,one_mul,corr_one,mul_one,corr_dipole h.free,h.diagonal] at ht
  rw [show evaluation (b i) / evaluation (a i) * evaluation (b j) / evaluation (a j) =
    shortLeg b a i * shortLeg b a j by rw [mul_div_assoc]; rfl] at ht
  have hb {i j : ι} (hij : i ≠ j) : twoPoint ν (b i - a j) ≤ U/2 := by
    have hu := (h.small.le_paths ∅ i j).trans (h.small.entry ∅ i j)
    rw [div_eq_mul_one_div]
    exact (h.bare i j hij _ _ (.inl rfl) (.inl rfl)).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hu]) h.ordinary.le)
  have hh := mul_le_mul (hb hne) (hb hne.symm) (by rw [← corr_dipole h.free]; exact corr_nonneg h.free _)
    (half_pos h.ordinary).le
  linarith only [ht,hh,sq_nonneg U]

theorem Pair.input (h : Pair ν b a V U B) : Input ν b a V U B := by
  refine ⟨h.free,h.small,h.ordinary,h.charge,h.diagonal,?_⟩
  intro i j hij S hs x y hx hy
  have hU := h.ordinary
  have hB := h.charge
  have hv := h.small.nonneg i j
  have hm (k : ι) : k ∈ S → k = i ∨ k = j := by simpa using @hs k
  by_cases hi : i ∈ S
  · obtain rfl := hx.unique hi
    by_cases hj : j ∈ S
    · obtain rfl := hy.unique hj
      have he : S = {i,j} := Finset.Subset.antisymm hs (by
        intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        exact ht.elim (fun he => he.symm ▸ hi) (fun he => he.symm ▸ hj))
      subst S
      rw [double b a hij]
      simp only [factor, Finset.mem_insert,Finset.mem_singleton, true_or,or_true,ite_true]
      refine (h.both i j hij).trans (le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (h.denominator hij) (by positivity)))
      field_simp
    have hu := h.first i j hij _ hy.either
    simp only [factor,ite_eq_left hi,ite_eq_right hj,mul_one]
    rw [show S = {i} from Finset.ext fun k => by
      rw [Finset.mem_singleton]
      exact ⟨fun hk => (hm k hk).resolve_right
        fun he => hj (he ▸ hk),fun he => he.symm ▸ hi⟩,single,h.mass]
    exact hu.trans_eq (by field_simp)
  by_cases hj : j ∈ S
  · obtain rfl := hy.unique hj
    have hu := h.second i j hij _ hx.either
    simp only [factor,ite_eq_left hj,ite_eq_right hi,mul_one]
    rw [show S = {j} from Finset.ext fun k => by
      rw [Finset.mem_singleton]
      exact ⟨fun hk => (hm k hk).resolve_left
        fun he => hi (he ▸ hk),fun he => he.symm ▸ hj⟩,single,h.mass]
    exact hu.trans_eq (by field_simp)
  have he : S = ∅ := Finset.eq_empty_of_forall_notMem fun k hk =>
    (hm k hk).elim (fun he => hi (he ▸ hk)) (fun he => hj (he ▸ hk))
  simp only [he,background,Finset.prod_empty,leg,one_mul,corr_dipole h.free,
    factor,Finset.notMem_empty,ite_false,mul_one,corr_one]
  exact h.bare i j hij _ _ hx.either hy.either

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row
end
