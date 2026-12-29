module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Bidegree

/-! The transverse coefficient of a scalar reading agrees with a
polynomial with convergent coefficients in the reduced direction ring.
The test includes directions based at nonclosed points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension

open MvPolynomial Selection.Terminal Selection.Valuation Selection.Projection

variable {ι α I : Type} [Fintype ι] {F : ι → Formal ι}
    {T : Observation ι α} {z : α} {p q : Formal ι} {n : ℕ}

def Represented (F : ι → Formal ι) (n : ℕ) (p : Formal ι) : Prop :=
  ∃ P : AnalyticDirection ι n,
    coefficientPolynomial n n p - map (inclusion ι) P ∈ (equations F n).radical

private theorem from_direction {u : Direction ι n}
    (h : ∀ a : Arc ι, IsLocalHom a → ∀ v : ι × Fin n → Series,
      (∀ i, ∀ j ≤ n, eval₂Hom a.toRingHom v (coefficientPolynomial n j (F i)) = 0) →
        eval₂Hom a.toRingHom v u = 0) : u ∈ (equations F n).radical := by
  have hw : ∀ i : ι × Fin n, 0 < Probe.weight i := fun i => Nat.succ_pos i.2.val
  have hi : Probe.Invariant Probe.weight (equations F n) := Probe.equations_invariant F n
  refine (Probe.radical_iff_curve (ι := ι) (β := ι × Fin n)
    (J := equations F n) (w := Probe.weight) (q := u) hw hi).mpr ?_
  intro φ hφ hk
  let a : Arc ι := { φ.toRingHom.comp C with commutes' := fun c => φ.commutes c }
  have ha : IsLocalHom a := by
    constructor
    intro x hx
    have hc : PowerSeries.constantCoeff (a x) = MvPowerSeries.constantCoeff x := by
      change PowerSeries.constantCoeff (φ (C x)) = _
      rw [hφ]
      change MvPowerSeries.constantCoeff (eval (fun _ : ι × Fin n => 0) (C x)) = _
      rw [eval_C]
    exact MvPowerSeries.isUnit_iff_constantCoeff.mpr (hc ▸ hx.map PowerSeries.constantCoeff)
  have he : eval₂Hom a.toRingHom (fun i => φ (X i)) = φ.toRingHom :=
    MvPolynomial.ringHom_ext (fun x => eval₂Hom_C _ _ _) (fun i => eval₂Hom_X' _ _ _)
  have hm := h a ha (fun i => φ (X i))
  rw [he] at hm
  have hf (i : ι) (j : ℕ) (hj : j ≤ n) : φ.toRingHom (coefficientPolynomial n j (F i)) = 0 :=
    hk (Ideal.subset_span ⟨i,j,hj,rfl⟩)
  exact hm hf

theorem Agrees.represented (h : Agrees F T z p) (ht : T.AnalyticTrace F) (n : ℕ) :
    Represented F n p := by
  obtain ⟨P,hP⟩ := h.transverse ht n
  refine ⟨P,from_direction ?_⟩
  intro a ha v hf
  rw [map_sub,sub_eq_zero]
  exact hP a ha v hf

theorem represented_of_conv (h : UniqueCFT.Rigidity.Approx.Conv p) : Represented F n p := by
  obtain ⟨P,hP⟩ := convergent_polynomial n n h
  exact ⟨P,by rw [hP,sub_self]; exact zero_mem _⟩

private theorem subtract (p q : Formal ι) (n m : ℕ) :
    coefficientPolynomial n m (p-q) =
      coefficientPolynomial n m p - coefficientPolynomial n m q := by
  unfold coefficientPolynomial
  induction m using Nat.strong_induction_on generalizing p q with
  | ind m ih =>
    cases m with
    | zero => rw [term,term,term,map_sub]
    | succ m =>
      rw [term,term,term,← mul_sub,← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sub,ih j.val j.isLt,sub_mul]

theorem Represented.sub (hp : Represented F n p) (hq : Represented F n q) :
    Represented F n (p-q) := by
  obtain ⟨P,hP⟩ := hp
  obtain ⟨Q,hQ⟩ := hq
  refine ⟨P-Q,?_⟩
  rw [subtract,map_sub,sub_sub_sub_comm]
  exact sub_mem hP hQ

variable [Fintype I] {g : I → Formal ι}

theorem criterion (hg : ∀ i, ∀ j < n, g i ∈ test F j)
    (hp : ∀ i, Represented F n (g i)) :
    ∃ P : I → AnalyticDirection ι n, ∀ a : I → Formal ι,
      (∑ i, a i * g i) ∈ through F n ↔
        (∑ i, C (a i) * map (inclusion ι) (P i)) ∈ (equations F n).radical := by
  choose P hP using hp
  refine ⟨P,fun a => ?_⟩
  rw [through_sum_iff hg]
  have he : (∑ i, C (a i) * coefficientPolynomial n n (g i)) -
      (∑ i, C (a i) * map (inclusion ι) (P i)) ∈ (equations F n).radical := by
    rw [← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [← mul_sub]
    exact Ideal.mul_mem_left _ _ (hP i)
  exact ⟨fun h => by simpa only [sub_sub_cancel] using sub_mem h he,
    fun h => by simpa only [sub_add_cancel] using add_mem he h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension
end
