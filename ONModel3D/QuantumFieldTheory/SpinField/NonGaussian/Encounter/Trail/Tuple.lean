module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail.Order
import Mathlib.Tactic.Abel

/-! The ordered odd-tuple bound of `large-charge/jointgate.md`.
Cutting both trails adds four labelled ends at each mark. Their
factorial cost combined with the original choice probability is at
most twelve, independently of the multiplicities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail

open Bridge Bridge.Orientation Bridge.Loop Bridge.Arm
open StatisticalMechanics.PhaseDiagram XY

variable {I : Type}
local notation "B" => List (I × I)

def addFour : List I → List I → List I
  | [], P => P
  | x::X, P => x::x::x::x::addFour X P

def turned (a b c d : I) (X : List I) : Charge I :=
  evaluation a * evaluation c * evaluation d * evaluation b *
    (labels (sources X) / labels (sinks X)) ^ 4

private theorem labels_add (X P : List I) : labels (X++P) = labels X * labels P := by
  simp [labels]

theorem turned_eq (a b c d : I) (X : List I) :
    labels (starts a c X (starts d b X [])) / labels (ends X (ends X [])) =
      turned a b c d X := by
  simp only [starts,ends,labels_cons,labels_add,labels_nil,turned]
  apply Additive.ofMul.injective
  simp only [ofMul_div,ofMul_mul,ofMul_pow,ofMul_one]
  abel

variable [DecidableEq I]

theorem count_addFour (X P : List I) (x : I) :
    (addFour X P).count x = 4 * X.count x + P.count x := by
  induction X with
  | nil => simp [addFour]
  | cons y Y ih =>
    simp only [addFour,List.count_cons,ih]
    omega

theorem turned_perm (a b c d : I) (X : List I) :
    (starts a c X (starts d b X []) ++ ends X (ends X [])).Perm (addFour X [a,b,c,d]) := by
  apply List.perm_iff_count.mpr
  intro i
  have h := (split_perm X).count_eq i
  rw [List.count_append] at h
  simp only [starts,ends,List.count_append,List.count_cons,List.count_nil,count_addFour]
  omega

def marks (l : B) (P X : List I) : ℝ :=
  (X.map fun x => chance (incidence l P x)).prod

theorem marks_nonneg (l : B) (P X : List I) : 0 ≤ marks l P X := by
  induction X with
  | nil => exact zero_le_one
  | cons x X ih => exact mul_nonneg (chance_nonneg _) ih

variable [Fintype I]

theorem marked_slots (l : B) (P : List I) {X : List I} (h : X.Nodup) :
    marks l P X * slots l (addFour X P) ≤ 12 ^ X.length * slots l P := by
  induction X with
  | nil => simp [marks,addFour]
  | cons x X ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    have he : incidence l (addFour X P) x = incidence l P x := by
      simp [incidence,count_addFour,List.count_eq_zero_of_not_mem hx]
    change chance (incidence l P x) * marks l P X * slots l (x::x::x::x::addFour X P) ≤ _
    rw [slots_cut, he, List.length_cons, pow_succ]
    have hp := marks_nonneg l P X
    have hq := slots_positive l (addFour X P)
    calc
      _ = (chance (incidence l P x) * growth (incidence l P x)) *
            (marks l P X * slots l (addFour X P)) := by ring
      _ ≤ 12 * (12 ^ X.length * slots l P) :=
        mul_le_mul (chance_growth _) (ih ht) (by positivity) (by norm_num)
      _ = _ := by ring

theorem pair_ordered (l : B) (a b c d : I) {X : List I} (h : X.Nodup) (hm : Odd X.length) :
    pair l a b c d (fun t u => marks l [a,b,c,d] X * (ways X t * ways X u)) ≤
      12 ^ X.length * orient l (turned a b c d X) := by
  have hv : vac = full ([] : List I) [] := (funext full_nil).symm
  have ho := through_le h hm d b [] []
  rw [← hv] at ho
  have ha := ((through_mono X a c ho).trans
    (through_le h hm a c (starts d b X []) (ends X []))) l
  change _ ≤ full _ _ _ at ha
  rw [full, slots_perm l (turned_perm _ _ _ _ _),turned_eq] at ha
  rw [pair_mul, pair_ways, ← mul_div_assoc, div_le_iff₀ (slots_positive _ _)]
  refine (mul_le_mul_of_nonneg_left ha (marks_nonneg _ _ _)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (marked_slots l [a,b,c,d] h)
    (orient_nonneg l _)).trans_eq (by ring)

theorem pair_backward (l : B) (a b c d : I) {X : List I} (h : X.Nodup) (hm : Odd X.length) :
    pair l a b c d (fun t u => marks l [a,b,c,d] X * (ways X t * ways X.reverse u)) ≤
      12 ^ X.length * orient l (turned a b c d X) := by
  have hp := pair_ordered l a d c b h hm
  rw [pair_mul,pair_ways] at hp ⊢
  have he : [a,d,c,b].Perm [a,b,c,d] := by
    apply List.perm_iff_count.mpr
    intro i
    simp only [List.count_cons]
    omega
  have ht : turned a d c b X = turned a b c d X := by
    unfold turned
    rw [mul_right_comm _ (evaluation b) (evaluation d)]
  have hg : marks l [a,d,c,b] X = marks l [a,b,c,d] X := by
    simp only [marks,incidence,he.count_eq]
  rw [hg,slots_perm _ he, ht] at hp
  rwa [through_reverse h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail
end
