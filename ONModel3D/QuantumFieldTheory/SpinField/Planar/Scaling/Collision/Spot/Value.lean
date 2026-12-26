module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit.Window

/-! Two lists encode the ordinary magnetic labels. Each
occurrence has its own position in the list, even when several of them
are read at the same site. Only opposite signs enter the pair bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open NonGaussian
open NonGaussian.Harmonic (Label)

variable {ι κ : Type} {q : ι → Label} {s : κ → Label}

theorem Simple.comp (h : Simple q) (f : κ → ι) : Simple (q ∘ f) :=
  fun i => h (f i)

theorem Simple.flip (h : Simple q) : Simple (Label.flip ∘ q) := by
  intro i
  rcases h i with hi|hi <;> simp [hi,Label.flip]

theorem Simple.sum (h : Simple q) (hs : Simple s) : Simple (Sum.elim q s) := by
  rintro (i|j)
  · exact h i
  · exact hs j

/-- Identifying the two signs does not require the word to be balanced. -/
theorem value_sum (ν : State) (t : ℝ) {k l : ℕ} (u : Fin k → Site) (v : Fin l → Site) :
    value ν t (Sum.elim (fun _ : Fin k => Label.plus) (fun _ : Fin l => Label.minus))
      (Sum.elim u v) = t^(k+l) * (siteMoment ν (List.ofFn u) (List.ofFn v)).re := by
  have hz : Threshold.axial ν 0 = 1 := by
    simpa [Threshold.axial] using (show twoPoint ν 0 = 1 from
      StatisticalMechanics.PhaseDiagram.spinTwoPoint_zero ν)
  simp only [value,Fintype.card_sum,Fintype.card_fin,siteMoment_re,Harmonic.kernel,
    Harmonic.norm,Harmonic.scale,Harmonic.value,Harmonic.product,Fintype.prod_sum_type,
    Sum.elim_inl,Sum.elim_inr,Label.unit,Label.atom,hz,Real.sqrt_one,Finset.prod_const_one,
    mul_one,inv_one,Bridge.Arm.labels,List.map_ofFn,List.prod_ofFn,Function.comp_apply,
    Finset.prod_inv_distrib,div_eq_mul_inv]
  rfl

variable [Fintype ι] {ν : State} {x : ι → Site} {t C : ℝ}

/-- Enumerate positive and negative occurrences separately. The order of
enumeration plays no role, including when one of the lists is empty. -/
theorem Simple.lists (h : Simple q) (ν : State) (t : ℝ) (x : ι → Site) :
    ∃ P N : List Site, P.length + N.length = Fintype.card ι ∧
      (∀ u ∈ P, ∃ i, q i = .plus ∧ x i = u) ∧
      (∀ v ∈ N, ∃ i, q i = .minus ∧ x i = v) ∧
      value ν t q x = t^(P.length + N.length) * (siteMoment ν P N).re := by
  classical
  let A (i : ι) := q i = Label.plus
  let e := (Fintype.equivFin {i // A i}).symm
  let f := (Fintype.equivFin {i // ¬A i}).symm
  let u := fun i => x (e i)
  let v := fun j => x (f j)
  have hm (j) : q (f j) = .minus := (h (f j)).resolve_left (f j).property
  have hcard : Fintype.card {i // A i} + Fintype.card {i // ¬A i} = Fintype.card ι :=
    Fintype.card_sum.symm.trans (Fintype.card_congr (Equiv.sumCompl A))
  refine ⟨List.ofFn u,List.ofFn v,?_,?_,?_,?_⟩
  · simpa only [List.length_ofFn] using hcard
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨e i,(e i).property,rfl⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨f i,hm i,rfl⟩
  · let Q := Sum.elim (fun i : {i // A i} => q i) (fun j : {i // ¬A i} => q j)
    let X := Sum.elim (fun i : {i // A i} => x i) (fun j : {i // ¬A i} => x j)
    have hq : Q ∘ (e.sumCongr f) = Sum.elim (fun _ => Label.plus) (fun _ => Label.minus) := by
      funext i
      cases i with
      | inl i => exact (e i).property
      | inr j => exact hm j
    have hx : X ∘ (e.sumCongr f) = Sum.elim u v := by
      funext i
      cases i <;> rfl
    have hr := Harmonic.Limit.reindex (e.sumCongr f) 0 ν Q X
    rw [hq,hx] at hr
    rw [List.length_ofFn,List.length_ofFn,← value_sum ν t u v,value,value,
      Harmonic.Word.use_cut ν 0 q A x,hr,Fintype.card_sum,Fintype.card_fin,
      Fintype.card_fin,hcard]

theorem value_nonneg (hν : IsFreeBoundaryState betaChi ν) (ht : 0 ≤ t)
    (q : ι → Label) (x : ι → Site) : 0 ≤ value ν t q x :=
  mul_nonneg (pow_nonneg ht _) (Harmonic.kernel_nonneg hν _ _ _)

/-- The number of positive labels need not be specified in advance. -/
theorem value_bound (hν : IsFreeBoundaryState betaChi ν) (ht : 0 ≤ t)
    (hq : Simple q) (hC : 0 ≤ C)
    (h : ∀ i j, q i = .plus → q j = .minus → t^2 * twoPoint ν (x i - x j) ≤ C) :
    0 ≤ value ν t q x ∧ value ν t q x ≤
      ((Fintype.card ι).factorial : ℝ) * (1+C)^Fintype.card ι := by
  refine ⟨value_nonneg hν ht _ _,?_⟩
  obtain ⟨P,N,hl,hp,hn,he⟩ := hq.lists ν t x
  have hc : P.length ≤ Fintype.card ι := hl ▸ Nat.le_add_right _ _
  rw [he]
  refine (scaled_siteMoment_le hν t P N hC ?_).trans
    (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hc)) ?_ (by positivity) (by positivity))
  · intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := hp _ hu
    obtain ⟨j,hj,rfl⟩ := hn _ hv
    exact h i j hi hj
  · exact (pow_le_pow_left₀ hC (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hC) hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
