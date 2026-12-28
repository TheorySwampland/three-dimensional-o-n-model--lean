module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping

/-! Projection to a sequence of growing finite boxes. Every fixed
word becomes visible at one finite level, with its correct probability
under each of the two laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading

open MeasureTheory Reference Asymptotics Filter Finset
open scoped Classical RealInnerProductSpace
open scoped Topology

open Clipping Detection

/-- An abstract report and the corresponding explicit finite table
can decide the same fiber predicate in different ways. -/
theorem same_filter {Y : Type*} {s : Finset Y} {p q : Y → Prop}
    {d : DecidablePred p} {e : DecidablePred q} (h : ∀ x, p x ↔ q x) :
    @Finset.filter Y p d s = @Finset.filter Y q e s := by
  obtain rfl : p = q := funext fun x => propext (h x)
  obtain rfl : d = e := Subsingleton.elim _ _
  rfl

/-- A common sequence of finite boxes. The support for each fixed
word can be chosen before the visit and used on every layer. -/
structure Exhaustion where
  box : ℕ → Finset Site
  start : box 0 = ∅
  increase : Monotone box
  cover : ∀ S : Finset Site, ∃ n, S ⊆ box n

variable {A : Type} [Fintype A] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Tests.cylinders (B : Tests A E) : Cylinders A (E →L[ℝ] ℝ) where
  read S := ContinuousLinearMap.pi fun w => ContinuousLinearMap.apply ℝ ℝ (B.word S w)
  restrict S T h d hd := by
    funext w
    change d (B.word S w) = 0
    rw [B.split S T h,map_sum]
    exact sum_eq_zero fun v _ => congrFun hd v

theorem Tests.entry (B : Tests A E) (S : Finset Site) (w : ↥S → A) (d : E →L[ℝ] ℝ) :
    B.cylinders.entry S w d = d (B.word S w) := rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] {B : Tests A E}

namespace Sample

variable {q : Letters A} (Q : Sample B q) (p : Letters A) (L : Exhaustion)

theorem entries_eq : B.cylinders.table Q.law = entries q := by
  funext S w
  exact Q.law_word _ _

omit [Fintype A] [MeasurableSingletonClass A] in
theorem start {S : Finset Site} (h : S = ∅) (p q : Letters A) (x : ↥S → A) :
    entries p S x = entries q S x := by
  subst S
  rw [empty p x,empty q x]

/-- Use the true finite laws at every level. Only the reference law
q is used to form the conditional averages. -/
def tower : Tower E where
  law n := record p q (L.box n)
  total n := Reading.total q (L.box n)
  start x _ := start L.start p q x
  parent n := project (L.increase (Nat.le_succ n))
  maps n x _ := @mem_univ (↥(L.box n) → A) _ (project (L.increase (Nat.le_succ n)) x)
  marginal n y _ := by
    refine Eq.trans ?_ (signed_fiber p q (L.increase (Nat.le_succ n)) y)
    exact sum_congr (same_filter fun _ => Iff.rfl) (fun _ _ => rfl)
  read n := Q.average (L.box n)

theorem conditional (N : ℕ) (S : Finset Site) (w : ↥S → A) :
    (Q.tower p L).Conditional N (B.word S w) := by
  intro n _ y _
  have hi := L.increase (Nat.le_succ n)
  refine ⟨Q.positive (L.box n) y,?_,?_⟩
  · refine Eq.trans ?_ (fiber q.toMeasure hi y)
    exact sum_congr (same_filter fun _ => Iff.rfl) (fun _ _ => rfl)
  refine (Q.average_word S (L.box n) w y).trans
    ((fiber (q.toMeasure.restrict (event S w)) hi y).symm.trans ?_)
  exact sum_congr (same_filter fun _ => Iff.rfl)
    (fun z _ => (Q.average_word S (L.box (n+1)) w z).symm)

theorem visible {N : ℕ} {S : Finset Site} (h : S ⊆ L.box N) (w : ↥S → A) :
    (Q.tower p L).Visible N (B.word S w) (entries p S w) (Q.law (B.word S w)) := by
  let J (n : ℕ) (x : ↥(L.box n) → A) := ∀ h' : S ⊆ L.box n, project h' x = w
  have he (n : ℕ) (hn : N ≤ n) (x : ↥(L.box n) → A) :
      J n x ↔ project (h.trans (L.increase hn)) x = w :=
    ⟨fun u => u (h.trans (L.increase hn)),fun t _ => t⟩
  refine ⟨Q.conditional p L N S w,J,?_,?_,?_,?_⟩
  · intro n hn x _
    refine (Q.known (h.trans (L.increase hn)) w x).trans ?_
    by_cases hx : J n x
    · rw [ite_eq_left hx,ite_eq_left ((he n hn x).mp hx)]
    rw [ite_eq_right hx,ite_eq_right (mt (he n hn x).mpr hx)]
  · intro n hn x _
    exact (he _ (hn.trans (Nat.le_succ n)) x).trans
      (he _ hn (project (L.increase (Nat.le_succ n)) x)).symm
  · refine Eq.trans ?_ (fiber p.toMeasure h w)
    exact sum_congr (same_filter fun x => he N le_rfl x) (fun _ _ => rfl)
  · rw [Q.law_word]
    refine Eq.trans ?_ (fiber q.toMeasure h w)
    exact sum_congr (same_filter fun x => he N le_rfl x) (fun _ _ => rfl)

end Sample

variable {ι : Type*} (L : Exhaustion) {q : ι → ℤ → Letters A}
    (Q : ∀ s i, Sample B (q s i)) (p : ι → ℤ → Letters A)

def reports (s : ι) (i : ℤ) := (Q s i).tower (p s i) L

def laws (s : ι) (i : ℤ) := (Q s i).law

theorem pattern (l : Filter ι) (i : ℤ) (S : Finset Site) :
    Clipping.Pattern l (reports L Q p) (laws Q) B.cylinders (fun s => entries (p s i)) i S := by
  intro w
  obtain ⟨N,hN⟩ := L.cover S
  exact ⟨B.word S w,N,B.entry S w,Eventually.of_forall fun s =>
    (Q s i).visible (p s i) L hN w⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading
