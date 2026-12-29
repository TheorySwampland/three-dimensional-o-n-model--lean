module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Quotient

/-! The vacuum factor of one more fixed label. Its series is a product of
the cumulants through this label with the earlier vacuum factors. For two
labels the products of single factors cancel and one joint cumulant
series is left. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open MeasureTheory PowerSeries Finset
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition hiding block
open Dose Dose.Forest Dose.Cumulant

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ} {M R K n q : ℕ}

theorem mass_equiv {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (F : (I → LatticeBond) → ℝ) :
    mass M R (fun x : J → LatticeBond => F (x ∘ e)) = mass M R F := by
  rw [mass,mass,Fintype.card_congr e]
  refine congrArg (· / _) (sum_nbij' (fun x => x ∘ e) (fun y => y ∘ e.symm) ?_ ?_ ?_ ?_ ?_)
  · exact fun x hx => Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hx (e i)
  · exact fun y hy => Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hy (e.symm i)
  · exact fun x _ => funext fun i => congrArg x (e.apply_symm_apply i)
  · exact fun y _ => funext fun i => congrArg y (e.symm_apply_apply i)
  exact fun _ _ => rfl

/-- Distribute the labels between two factors. -/
def spread (f g : Vacuum) : Vacuum := fun _ x =>
  ∑ s ∈ univ.powerset, f s.card (select s x) * g sᶜ.card (select sᶜ x)

private theorem mass_pieces (f g : Vacuum) (s : Finset (Fin n)) :
    mass M R (fun x => f s.card (select s x) * g sᶜ.card (select sᶜ x)) =
      mass M R (f s.card) * mass M R (g sᶜ.card) := by
  let e : Fin s.card ⊕ Fin sᶜ.card ≃ Fin n :=
    (Equiv.sumCongr s.equivFin.symm (sᶜ.equivFin.symm.trans
      (Equiv.subtypeEquivRight fun _ => mem_compl))).trans (Equiv.sumCompl (· ∈ s))
  rw [← mass_split,← mass_equiv e]
  rfl

theorem series_spread (f g : Vacuum) :
    series M R (spread f g) = series M R f * series M R g := by
  ext n
  have h := series_mul M R f (fun k => mass M R (g k)) n
  change coeff n (series M R f * series M R g) = _ at h
  rw [h,series,coeff_mk]
  refine congrArg (· / _) ?_
  unfold spread
  rw [mass_additive M R _ (fun (s : Finset (Fin n)) x =>
    f s.card (select s x) * g sᶜ.card (select sᶜ x))]
  have hc (s : Finset (Fin n)) : mass M R (g sᶜ.card) = mass M R (g (n - s.card)) :=
    congrArg (fun j => mass M R (g j)) (by rw [card_compl,Fintype.card_fin])
  simp only [mass_pieces,hc]
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using
    sum_powerset_apply_card (x := (univ : Finset (Fin n)))
      (fun j => mass M R (f j) * mass M R (g (n-j)))

/-- The truncated joint cumulants of the summed labels and some fixed ones. -/
def joined (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R K : ℕ)
    (z : Fin q → LatticeBond) (s : Finset (Fin q)) : Vacuum :=
  fun n x => truncate K (block ν T M R (Sum.elim x z)) ((univ : Finset (Fin n)).disjSum s)

private def lift (A : Finset (Fin n)) (q : ℕ) : Fin A.card ⊕ Fin q ↪ Fin n ⊕ Fin q :=
  (A.equivFin.symm.toEmbedding.trans (.subtype (· ∈ A))).sumMap (.refl _)

private theorem lift_map (A : Finset (Fin n)) (s : Finset (Fin q)) :
    ((univ : Finset (Fin A.card)).disjSum s).map (lift A q) = A.disjSum s := by
  have hA (i : Fin n) : i ∈ A ↔ ∃ a, (A.equivFin.symm a).val = i :=
    ⟨fun h => ⟨A.equivFin ⟨i,h⟩,by simp⟩,by rintro ⟨a,rfl⟩; exact (A.equivFin.symm a).2⟩
  ext i
  rcases i with i | i <;> simp [lift,Function.Embedding.sumMap,hA]

private theorem lift_labels (x : Fin n → LatticeBond) (z : Fin q → LatticeBond)
    (A : Finset (Fin n)) : Sum.elim x z ∘ lift A q = Sum.elim (select A x) z := by
  funext i
  rcases i with i | i <;> rfl

private theorem absorbed_select (z : Fin q → LatticeBond) (s : Finset (Fin q))
    (x : Fin n → LatticeBond) (A : Finset (Fin n)) :
    absorbed ν T M R K z s A.card (select A x) =
      expo (-truncate K (block ν T M R (Sum.elim x z))) (A.disjSum s) := by
  rw [absorbed,← lift_labels,← vacuum_map,lift_map]

private theorem joined_select (z : Fin q → LatticeBond) {s : Finset (Fin q)} (hs : s.Nonempty)
    (x : Fin n → LatticeBond) (A : Finset (Fin n)) :
    joined ν T M R K z s A.card (select A x) =
      truncate K (block ν T M R (Sum.elim x z)) (A.disjSum s) := by
  have hn : ((univ : Finset (Fin A.card)).disjSum s).Nonempty :=
    hs.elim fun i hi => ⟨Sum.inr i,inr_mem_disjSum.mpr hi⟩
  rw [joined,← lift_labels,← lift_map A s]
  simp only [truncate,Series.cut,card_map,block,cumul_apply]
  rw [cumulant_map (mean ν) (lift A q) _ hn]
  rfl

theorem absorbed_insert (z : Fin q → LatticeBond) {a : Fin q} {s : Finset (Fin q)} (ha : a ∉ s)
    (x : Fin n → LatticeBond) :
    absorbed ν T M R K z (insert a s) n x = -∑ s' ∈ s.powerset,
      spread (joined ν T M R K z (insert a s')) (absorbed ν T M R K z (s \ s')) n x := by
  let k := truncate K (block ν T M R (Sum.elim x z))
  let B := (univ : Finset (Fin n)).disjSum s
  have hB : Sum.inr a ∉ B := fun h => ha (inr_mem_disjSum.mp h)
  have hi (A : Finset (Fin n)) (s' : Finset (Fin q)) :
      insert (Sum.inr a) (A.disjSum s') = A.disjSum (insert a s') := by
    ext i
    rcases i with i | i <;> simp
  have hd (A : Finset (Fin n)) (s' : Finset (Fin q)) :
      B \ A.disjSum s' = Aᶜ.disjSum (s \ s') := by
    ext i
    rcases i with i | i <;> simp [B]
  have h : absorbed ν T M R K z (insert a s) n x = expo (-k) (insert (Sum.inr a) B) :=
    congrArg (expo (-k)) (hi univ s).symm
  rw [h,expo_insert _ hB,Series.mul_apply,← sum_neg_distrib]
  let f (s' : Finset (Fin q)) (A : Finset (Fin n)) :=
    -(k (A.disjSum (insert a s')) * expo (-k) (Aᶜ.disjSum (s \ s')))
  have hs : (∑ S ∈ B.powerset, Series.slot (Sum.inr a) (-k) S * expo (-k) (B \ S)) =
      ∑ p ∈ s.powerset ×ˢ (univ : Finset (Finset (Fin n))), f p.1 p.2 := by
    refine sum_nbij' (fun S => (S.toRight,S.toLeft)) (fun p => p.2.disjSum p.1) ?_ ?_
      (fun S _ => toLeft_disjSum_toRight) (fun p _ => by simp) fun S hS => ?_
    · intro S hS
      refine mem_product.mpr ⟨mem_powerset.mpr fun i hi => ?_,mem_univ _⟩
      exact inr_mem_disjSum.mp (mem_powerset.mp hS (mem_toRight.mp hi))
    · intro p hp
      have hp' := mem_powerset.mp (mem_product.mp hp).1
      exact mem_powerset.mpr (disjSum_mono (subset_univ _) hp')
    have hn : Sum.inr a ∉ S := fun h => hB (mem_powerset.mp hS h)
    rw [Series.slot_apply _ hn]
    dsimp only [f]
    rw [← hi,← hd,toLeft_disjSum_toRight,Series.neg_apply,neg_mul]
  rw [hs,sum_product]
  refine sum_congr rfl fun s' _ => ?_
  rw [spread,← sum_neg_distrib]
  refine sum_congr (by simp) fun A _ => ?_
  rw [joined_select z (insert_nonempty _ _),absorbed_select]

theorem absorbed_series (z : Fin q → LatticeBond) {a : Fin q} {s : Finset (Fin q)} (ha : a ∉ s) :
    series M R (absorbed ν T M R K z (insert a s)) = -∑ s' ∈ s.powerset,
      series M R (joined ν T M R K z (insert a s')) *
        series M R (absorbed ν T M R K z (s \ s')) := by
  ext n
  have h : mass M R (absorbed ν T M R K z (insert a s) n) = -∑ s' ∈ s.powerset,
      mass M R (spread (joined ν T M R K z (insert a s')) (absorbed ν T M R K z (s \ s')) n) := by
    rw [← mass_additive]
    simp only [mass,funext (absorbed_insert (ν := ν) (T := T) (M := M) (R := R) (K := K) z ha
      (n := n)),sum_neg_distrib,neg_div]
  simp only [map_neg,map_sum,← series_spread]
  rw [series,coeff_mk,h,neg_div,sum_div]
  exact congrArg Neg.neg (sum_congr rfl fun s' _ => by rw [series,coeff_mk])

/-- The joint cumulant is all that is left of the vacuum for a pair. -/
theorem absorbed_pair (z : Fin 2 → LatticeBond) :
    let V := series M R (vacuum ν T M R K)
    V * series M R (absorbed ν T M R K z univ) -
        series M R (absorbed ν T M R K z {0}) * series M R (absorbed ν T M R K z {1}) =
      -(series M R (joined ν T M R K z univ) * (V * V)) := by
  intro V
  have hV : series M R (absorbed ν T M R K z ∅) = V := by rw [absorbed_empty]
  have h₀ := absorbed_series (ν := ν) (T := T) (M := M) (R := R) (K := K) z
    (a := 0) (s := ∅) (by decide)
  have h₁ := absorbed_series (ν := ν) (T := T) (M := M) (R := R) (K := K) z
    (a := 0) (s := {1}) (by decide)
  have hu : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = univ := by decide
  have hp : ({1} : Finset (Fin 2)).powerset = {∅,{1}} := by decide
  rw [powerset_empty,sum_singleton,sdiff_empty,hV,insert_empty_eq] at h₀
  rw [hp,sum_pair (by decide),sdiff_empty,insert_empty_eq,Finset.sdiff_self,hV,hu] at h₁
  rw [h₀,h₁]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
end
