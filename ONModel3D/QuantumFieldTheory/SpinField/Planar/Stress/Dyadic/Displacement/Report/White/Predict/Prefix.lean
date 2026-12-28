module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Cover

/-!
# Revealing a rectangle with one prefix per coordinate
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict.Budget


open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open Layer Layer.Ramp
open PhaseDiagram.Pressure (box_mem_iff)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {e : Site × Site}
    {s m : ℕ} {A : ℝ} {i : Fin 3} {x : Site}

def edge (e : Site × Site) (i : Fin 3) (s k : ℕ) : ℤ :=
  e.1 i + k * ((s : ℤ) + 1)

def initial (e : Site × Site) (i : Fin 3) (s k : ℕ) : Site × Site :=
  (e.1,Function.update e.2 i (min (e.2 i) (edge e i s k - 1)))

def slab (e : Site × Site) (i : Fin 3) (s k : ℕ) : Site × Site :=
  (Function.update e.1 i (edge e i s k),(initial e i s (k+1)).2)

theorem mem_initial {k : ℕ} :
    x ∈ rect (initial e i s k) ↔ x ∈ rect e ∧ x i < edge e i s k := by
  rw [mem_rect,mem_rect]
  constructor
  · intro h
    have hi := h i
    simp only [initial,Function.update_self] at hi
    refine ⟨?_,by omega⟩
    intro j
    by_cases hj : j = i
    · subst j
      omega
    · simpa only [initial,Function.update_of_ne hj] using h j
  · rintro ⟨h,hl⟩ j
    by_cases hj : j = i
    · subst j
      simp only [initial,Function.update_self]
      have := h i
      omega
    · simpa only [initial,Function.update_of_ne hj] using h j

theorem mem_slab {k : ℕ} :
    x ∈ rect (slab e i s k) ↔
      x ∈ rect e ∧ edge e i s k ≤ x i ∧ x i < edge e i s (k+1) := by
  have he : e.1 i ≤ edge e i s k := le_add_of_nonneg_right (by positivity)
  rw [mem_rect,mem_rect]
  constructor
  · intro h
    have hi := h i
    simp only [slab,initial,Function.update_self] at hi
    refine ⟨?_,by omega,by omega⟩
    intro j
    by_cases hj : j = i
    · subst j
      omega
    · simpa only [slab,initial,Function.update_of_ne hj] using h j
  · rintro ⟨h,hl,hu⟩ j
    by_cases hj : j = i
    · subst j
      simp only [slab,initial,Function.update_self]
      have := h i
      omega
    · simpa only [slab,initial,Function.update_of_ne hj] using h j

theorem edge_step (e : Site × Site) (i : Fin 3) (s k : ℕ) :
    edge e i s (k+1) = edge e i s k + ((s:ℤ)+1) := by
  unfold edge
  push_cast
  ring

theorem initial_step (e : Site × Site) (i : Fin 3) (s k : ℕ) :
    rect (initial e i s (k+1)) = rect (initial e i s k) ∪ rect (slab e i s k) := by
  ext x
  rw [Finset.mem_union,mem_initial,mem_initial,mem_slab,edge_step]
  constructor
  · rintro ⟨hx,hu⟩
    rcases lt_or_ge (x i) (edge e i s k) with hl|hl
    · exact Or.inl ⟨hx,hl⟩
    · exact Or.inr ⟨hx,hl,hu⟩
  · rintro (⟨hx,hl⟩|⟨hx,_,hu⟩)
    · exact ⟨hx,by omega⟩
    · exact ⟨hx,hu⟩

theorem initial_zero (e : Site × Site) (i : Fin 3) (s : ℕ) :
    rect (initial e i s 0) = ∅ := by
  ext x
  rw [mem_initial]
  simp only [edge, Nat.cast_zero, zero_mul, add_zero, Finset.notMem_empty, iff_false]
  exact fun h => (not_lt.mpr ((mem_rect.mp h.1) i).1) h.2

def Narrow (s : ℕ) (I : Finset (Fin 3)) (e : Site × Site) : Prop :=
  ∀ x ∈ rect e, ∀ i : Fin 3, x i < e.1 i + (if i ∈ I then 49 else 1) * ((s:ℤ)+1)

theorem Narrow.end_eq {I : Finset (Fin 3)} (h : Narrow s (insert i I) e) :
    rect (initial e i s 49) = rect e := by
  ext x
  rw [mem_initial]
  refine ⟨fun hx => hx.1,fun hx => ⟨hx,?_⟩⟩
  simpa only [edge,Nat.cast_ofNat, Finset.mem_insert_self, ite_true] using h x hx i

theorem Narrow.child {I : Finset (Fin 3)} (h : Narrow s (insert i I) e)
    (hi : i ∉ I) (k : ℕ) : Narrow s I (slab e i s k) := by
  intro x hx j
  have he := mem_slab.mp hx
  by_cases hj : j = i
  · subst j
    rw [edge_step] at he
    simpa only [slab, Function.update_self, ite_eq_right hi, one_mul] using he.2.2
  · simpa only [slab, Function.update_of_ne hj, Finset.mem_insert, hj, false_or] using h x he.1 j

theorem Narrow.small (h : Narrow s ∅ e) {c : Site} (hc : c ∈ rect e) :
    rect e ⊆ move c (box s) := by
  intro x hx
  have hd : x-c ∈ box s := by
    rw [box_mem_iff]
    intro j
    have hl := mem_rect.mp hc j
    have hu := mem_rect.mp hx j
    have hm := h x hx j
    have hn := h c hc j
    simp only [Finset.notMem_empty, ite_false, one_mul] at hm hn
    rw [Pi.sub_apply]
    omega
  have he := (mem_move c _).mpr hd
  rwa [add_comm,sub_add_cancel] at he

def Bound (ν : ProbabilityMeasure (SpinConfiguration 2)) (s m : ℕ) (A : ℝ) : Prop :=
  ∀ (c : Site) (K : Finset (Site × Site)), K.card ≤ m →
    ∀ P Q : Finset Site, P ⊆ move c (box s) → Disjoint Q (move c (box (2*s))) →
      Disjoint P (K.biUnion rect) → Disjoint Q (K.biUnion rect) →
      cmi ν (K.biUnion rect) P Q ≤ A

private theorem trim (ν : ProbabilityMeasure (SpinConfiguration 2)) (J P Q : Finset Site) :
    cmi ν J (P \ J) Q = cmi ν J P Q := by
  rw [cmi,cmi,Finset.union_sdiff_self_eq_union]

/-- A whole initial segment of the subdivision is one rectangle.
Each coordinate costs at most one extra known rectangle. -/
theorem cost (h : Bound ν s m A) (hA : 0 < A) (Q : Finset Site) (I : Finset (Fin 3))
    (K : Finset (Site × Site)) (hk : K.card + I.card ≤ m)
    (e : Site × Site) (he : Narrow s I e)
    (hQ : Disjoint Q (rect e)) (hK : Disjoint Q (K.biUnion rect))
    (hs : ∀ c ∈ rect e, Disjoint Q (move c (box (2*s)))) :
    cmi ν (K.biUnion rect) (rect e) Q ≤ 49^I.card * A := by
  induction I using Finset.induction_on generalizing K e with
  | empty =>
    rw [Finset.card_empty,pow_zero,one_mul]
    rcases (rect e).eq_empty_or_nonempty with hempty | ⟨c,hc⟩
    · simpa [hempty,cmi] using hA.le
    rw [← trim]
    exact h c K (by omega) _ _ (Finset.sdiff_subset.trans (he.small hc))
      (hs c hc) Finset.sdiff_disjoint hK
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hk ⊢
    have hstep (k : ℕ) : cmi ν (K.biUnion rect) (rect (initial e i s k)) Q ≤
        k * (49^I.card * A) := by
      induction k with
      | zero => simp [initial_zero,cmi]
      | succ k hprev =>
        have hf : rect (initial e i s k) ⊆ rect e := fun _ hx => (mem_initial.mp hx).1
        have ha : rect (slab e i s k) ⊆ rect e := fun _ hx => (mem_slab.mp hx).1
        have hb : (insert (initial e i s k) K).card + I.card ≤ m := by
          have := Finset.card_insert_le (initial e i s k) K
          omega
        have hd : Disjoint Q ((insert (initial e i s k) K).biUnion rect) := by
          rw [Finset.biUnion_insert,Finset.disjoint_union_right]
          exact ⟨hQ.mono_right hf,hK⟩
        have hh := ih _ hb _ (he.child hi k) (hQ.mono_right ha) hd
          (fun c hc => hs c (ha hc))
        rw [Finset.biUnion_insert] at hh
        rw [initial_step, Layer.Ramp.split, trim, Nat.cast_succ, add_mul, one_mul]
        exact add_le_add hprev hh
    have hf := hstep 49
    rw [he.end_eq, Nat.cast_ofNat] at hf
    rw [pow_succ',mul_assoc]
    exact hf

/-- Six exterior faces and one prefix in each of the three axes suffice. -/
theorem strip (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A)
    (h : ∀ᶠ s : ℕ in atTop, Bound ν s 9 A) : StripBudget ν := by
  refine ⟨49^(Finset.univ : Finset (Fin 3)).card * A,by positivity,?_⟩
  obtain ⟨R,hr⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (8*R)] with r hR
  intro d T hlo _ L
  let V := d.D (L+T)
  let U := d.D (L+L)
  let K := frame (ends d (L+T))
  have hp : d.D L ⊆ U := d.mono (by omega)
  have hu : U ⊆ V := d.mono (by unfold L; omega)
  have hd : Disjoint V (K.biUnion rect) := by
    simpa only [rect_ends] using frame_disjoint (ends d (L+T))
  have hh : neighborhood V ⊆ V ∪ K.biUnion rect := by
    simpa only [rect_ends] using frame_contains (ends d (L+T))
  have hk : K.card + (Finset.univ : Finset (Fin 3)).card ≤ 9 :=
    Nat.add_le_add (frame_card _) (by decide : (Finset.univ : Finset (Fin 3)).card ≤ 3)
  have hn : Narrow (r/8) Finset.univ (ends d L) := by
    intro x hx i
    have hv := ((box_mem_iff _ _).mp (Layer.Ramp.width d x hx) i).2
    rw [Pi.sub_apply] at hv
    push_cast at hv
    rw [ite_eq_left (Finset.mem_univ _)]
    unfold L
    omega
  have hq : Disjoint (V \ U) (d.D L) :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (hp hy)
  have hs := Layer.Ramp.gap d T
  rw [price_cmi hν hp hu hd hh, ← rect_ends d L]
  exact cost (hr (r/8) (by omega)) hA (V \ U) Finset.univ K hk _ hn
    (by rw [rect_ends]; exact hq) (hd.mono_left Finset.sdiff_subset)
    (by rw [rect_ends]; exact hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict.Budget
end
