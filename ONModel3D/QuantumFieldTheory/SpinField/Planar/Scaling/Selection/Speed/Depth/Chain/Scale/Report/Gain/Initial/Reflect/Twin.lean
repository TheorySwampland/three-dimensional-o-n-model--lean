module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Screen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two disjoint same-sign cores force a contrast of that sign
outside the exceptional ring and other bad sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset StatisticalMechanics Reference
open Recovery.Letter (Word)
open scoped Classical

variable {K : ℕ} {b : Bands K} {I U V : Finset Site} {T L : Site → ℝ}
    {θ δ η : ℝ} {s : Bool}

/-- The portions outside the two test neighborhoods. A bad site on
the tested pair and outside both cores must lie in this region. -/
def away (I : Finset Site) (b : Bands K) (j : Fin (K^2 + 1)) (z w : Site) : Finset Site :=
  (I \ StatisticalMechanics.move z (box (b.edge j))) \ StatisticalMechanics.move w (box (b.edge j))

private theorem orient_two (s : Bool) (x y z : ℝ) :
    orient s x + orient s y - |z| ≤ orient s (z+(x+y)) := by
  cases s <;> simp only [orient, Bool.false_eq_true, ite_false, ite_true] <;>
    linarith only [le_abs_self z, neg_le_abs z]

theorem two_cores (hδ : 0 ≤ δ) (hu : U ⊆ I) (hv : V ⊆ I) (hd : Disjoint U V)
    (ha : η < orient s (∑ i ∈ U, T i)) (hb : η < orient s (∑ i ∈ V, T i))
    (h : ∀ i ∈ I, i ∉ U → i ∉ V → |T i| ≤ δ) :
    2*η - I.card*δ ≤ orient s (∑ i ∈ I, T i) := by
  let W := I \ (U ∪ V)
  have hw : |∑ i ∈ W, T i| ≤ I.card * δ := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ δ fun i hi => ?_).trans ?_)
    · obtain ⟨hi, h₀⟩ := mem_sdiff.mp hi
      exact h i hi (fun he => h₀ (mem_union_left _ he)) (fun he => h₀ (mem_union_right _ he))
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hδ
  rw [← sum_sdiff (union_subset hu hv), sum_union hd, two_mul]
  exact (sub_le_sub (add_le_add ha.le hb.le) hw).trans (orient_two _ _ _ _)

theorem two_alarms {z w : Site} {j : Fin (K^2+1)} (hδ : 0 ≤ δ)
    (hz : alarm L T θ δ η b z j (false,s)) (hw : alarm L T θ δ η b w j (false,s))
    (hu : StatisticalMechanics.move z (box (b.core j)) ⊆ I) (hv : StatisticalMechanics.move w (box (b.core j)) ⊆ I)
    (hd : Disjoint (StatisticalMechanics.move z (box (b.core j))) (StatisticalMechanics.move w (box (b.core j))))
    (hfar : ∀ i ∈ away I b j z w, ¬ badPoint L T θ δ i) :
    (∀ i ∈ I, |L i| ≤ θ) ∧ 2*η - I.card*δ ≤ orient s (∑ i ∈ I, T i) := by
  simp only [alarm, Bool.false_eq_true, ite_false] at hz hw
  have hb (i : Site) (hi : i ∈ I) (hbad : badPoint L T θ δ i) :
      i ∈ StatisticalMechanics.move z (box (b.core j)) ∨ i ∈ StatisticalMechanics.move w (box (b.core j)) := by
    by_cases hz' : i ∈ StatisticalMechanics.move z (box (b.edge j))
    · exact .inl (hz.2.1 _ hz' hbad)
    by_cases hw' : i ∈ StatisticalMechanics.move w (box (b.edge j))
    · exact .inr (hw.2.1 _ hw' hbad)
    exact False.elim (hfar i (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,hz'⟩,hw'⟩) hbad)
  constructor
  · intro i hi
    by_contra! h
    exact h.not_ge ((hb i hi (.inl h)).elim (hz.1 _) (hw.1 _))
  refine two_cores hδ hu hv hd hz.2.2 hw.2.2 fun i hi hz' hw' => le_of_not_gt fun h => ?_
  exact (hb i hi (.inr h)).elim hz' hw'

section
variable {A : Type} [Nonempty A] [MeasurableSpace A]
    {m n r R : ℕ} {p q : Letters A} {f : Word A m → ℝ}
    {O N : Set (Word A R)} {t u : ℝ}

def occurs (p q : Letters A) (f : Word A m → ℝ) (θ δ η : ℝ) (b : Bands K)
    (z : Site) (j : Fin (K^2+1)) (e : Bool × Bool) : Set (Word A R) :=
  {x | alarm (logAt p q m x) (fun i => f (slice i m x)) θ δ η b z j e}

def twin (p q : Letters A) (f : Word A m → ℝ) (θ δ η : ℝ) (b : Bands K)
    (z w : Site) (j : Fin (K^2+1)) (e : Bool × Bool) : Set (Word A R) :=
  occurs p q f θ δ η b z j e ∩ occurs p q f θ δ η b w j e

theorem Screen.twin {z w : Site} {j : Fin (K^2+1)}
    (h : Screen p q f θ δ t r n O N) (hδ : 0 ≤ δ)
    (hz : StatisticalMechanics.move z (box (b.core j)) ⊆ box n)
    (hw : StatisticalMechanics.move w (box (b.core j)) ⊆ box n)
    (hd : Disjoint (StatisticalMechanics.move z (box (b.core j)))
      (StatisticalMechanics.move w (box (b.core j))))
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hs : u + t ≤ 2*η - (box n).card*δ)
    {x : Word A R} (hx : x ∈ twin p q f θ δ η b z w j (false,s))
    (ho : x ∉ O) (hn : x ∉ N) (hfar : x ∉ faultSet p q f θ δ (away (box n) b j z w))
    (hp : 0 < entries p (box R) x) (hq : 0 < entries q (box R) x) :
    u / 3 * (entries p (box R) x + entries q (box R) x) ≤
      orient s (entries p (box R) x - entries q (box R) x) := by
  obtain ⟨hl, ht⟩ := two_alarms hδ hx.1 hx.2 hz hw hd
    (fun i hi h₀ => hfar (Set.mem_iUnion₂.mpr ⟨i, hi, h₀⟩))
  exact (h.reliable _ ho hn hl).weighted hp hq s hu hu' (hs.trans ht)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
