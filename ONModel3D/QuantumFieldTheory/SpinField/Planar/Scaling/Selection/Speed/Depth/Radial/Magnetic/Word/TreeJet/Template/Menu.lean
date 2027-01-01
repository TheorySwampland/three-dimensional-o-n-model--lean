module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Sweep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Encode a template as a signed finite sum of private readings, with separate real and formal outputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {S : Finset Site} {U : Set Site}
    {k n : ℕ} {r q δ ε η M K H : ℝ}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) J} {P : Kernel (↥S → A) I}
    {D : Scalar.Charge I} {E : Scalar.Charge J}
    {f : I → Direction}

structure Menu (Ω : Type) where
  ι : Type
  [finite : Fintype ι]
  alphabet : ι → Type
  [letters : ∀ i, Fintype (alphabet i)]
  p : ∀ i, Kernel Ω (alphabet i)
  w : ι → ℝ
  f : ∀ i, alphabet i → Direction
  g : ∀ i, alphabet i → ℝ

attribute [instance] Menu.finite Menu.letters

namespace Menu

variable (L : Menu (↥S → A))

def value := ∑ i, (fun _ => C (L.w i)) * report (L.p i) (L.f i)

def inside (Q : Model (↥S → A)) (T : Kernel (↥S → A) J) (k : ℕ) (r δ : ℝ) (y : J) :=
  ∑ i, C (L.w i) * Q.predict T (L.p i) k r δ (L.f i) y

def real (Q : Model (↥S → A)) (T : Kernel (↥S → A) J) (y : J) :=
  ∑ i, L.w i * Q.average T (L.p i) (L.g i) y

def exterior (Q : Model (↥S → A)) (P : Kernel (↥S → A) I) (f : I → Direction) :=
  ∑ i, C (L.w i) * Q.mean ((L.p i).join P) (fun a => C (L.g i a.1) * f a.2)

def row (Q : Model (↥S → A)) (P : Kernel (↥S → A) I) (f : I → ℝ) :=
  ∑ i, L.w i * ∑ a, Q.charge ((L.p i).join P) a * (L.g i a.1 * f a.2)

theorem slice (Q : Model (↥S → A)) (P : Kernel (↥S → A) I) (f : I → Direction)
    (r : ℝ) (n : ℕ) :
    observe n r (L.exterior Q P f) = L.row Q P (Scalar.slice r f n) := by
  simp only [exterior,row,map_sum,Scalar.observe_const,Scalar.slice_mean]

end Menu

namespace Menu

structure Bound (L : Menu (↥S → A)) (k : ℕ) (r δ K H : ℝ) : Prop where
  total : ∑ i, |L.w i| ≤ H
  cap : 1 ≤ K
  scalar : ∀ i y, |L.g i y| ≤ K
  price : ∀ i y, testNorm k r (L.f i y) ≤ K
  change : ∀ i y, testNorm k r (L.f i y - C (L.g i y)) ≤ δ

variable {L : Menu (↥S → A)}

omit [Fintype A] in
theorem Bound.weight (h : L.Bound k r δ K H) (he : 0 ≤ ε) :
    ∑ i, testNorm k r (C (L.w i)) * ε ≤ H * ε := by
  simp only [testNorm,radius_C,realNorm_eq,← sum_mul]
  exact mul_le_mul_of_nonneg_right h.total he

omit [Fintype A] in
theorem Bound.guard (h : L.Bound k r δ K H) (hd : ∀ i, Located (L.p i) U) :
    Guard k r U L.value (H*K) := by
  have hp := zero_le_one.trans h.cap
  have he (i) := (Guard.constant k r U (C (L.w i))).mul
    ((hd i).guard (L.f i) hp (h.price i))
  exact (Guard.sum univ (fun i _ => he i)).mono (Set.union_subset (Set.Subset.refl _)
    (Set.Subset.refl _)) (h.weight hp)

theorem Bound.predict (h : L.Bound k r ε K H) (hd : ∀ i, Passage Q k r δ η U T (L.p i))
    (hδ : 0 ≤ δ) (hu : δ ≤ 1/2) (he : 0 ≤ η) :
    Prediction Q k r U T L.value (L.inside Q T k r δ) (H*(3*K)) (H*(η*K)) := by
  have hk := zero_le_one.trans h.cap
  have hh (i) : Prediction Q k r U T (report (L.p i) (L.f i))
      (Q.predict T (L.p i) k r δ (L.f i)) (3*K) (η*K) :=
    ⟨(hd i).paired hδ hu he _ hk (h.price i),fun y =>
      Q.predict_bound T (L.p i) hδ hu _ (h.price i) y ((hd i).positive y)⟩
  exact (Prediction.sum fun i => (hh i).scale (C (L.w i))).mono (Set.Subset.refl _)
    (h.weight (by positivity)) (h.weight (by positivity))

end Menu

namespace Menu
variable {L : Menu (↥S → A)}

theorem Bound.real (h : L.Bound k r ε K H) (ht : ∀ o, 0 < Q.charge T o) (y : J) :
    |L.real Q T y| ≤ H*K := by
  unfold Menu.real
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun i _ => ?_)
    ((sum_mul ..).symm.trans_le (mul_le_mul_of_nonneg_right h.total (zero_le_one.trans h.cap))))
  rw [abs_mul]
  unfold Model.average
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
  simp only [abs_mul,abs_of_nonneg (Q.conditional_nonneg ..)]
  exact Q.average_bound T (L.p i) y (ht y) (f := fun o => |L.g i o|) (h.scalar i)

theorem Bound.variation (h : L.Bound k r ε K H) (ht : ∀ o, 0 < Q.charge T o)
    (hδ : 0 ≤ δ) (hu : δ ≤ 1/2) (he : 0 ≤ ε) (y : J) :
    testNorm k r (L.inside Q T k r δ y-C (L.real Q T y)) ≤ H*(4*δ*K+ε) := by
  have hk := zero_le_one.trans h.cap
  rw [inside,Menu.real,map_sum,← sum_sub_distrib]
  refine (map_sum_le_sum ..).trans (le_trans (sum_le_sum fun i _ => ?_)
    (h.weight (by positivity)))
  rw [map_mul,← mul_sub]
  refine (map_mul_le_mul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (apply_nonneg ..))
  rw [← sub_add_sub_cancel _ (Q.plain T (L.p i) (L.f i) y)]
  refine (map_add_le_add _ _ _).trans (add_le_add
    ((Q.predict_change T (L.p i) hδ hu k r (L.f i) y).trans
      (mul_le_mul_of_nonneg_left (Q.average_bound T (L.p i) y (ht y)
        (f := fun o => testNorm k r (L.f i o)) (h.price i)) (by positivity))) ?_)
  rw [Model.plain,Model.average,map_sum,← sum_sub_distrib]
  refine (map_sum_le_sum ..).trans (le_trans (sum_le_sum fun o _ => ?_)
    (Q.average_bound T (L.p i) y (ht y)
      (f := fun o => testNorm k r (L.f i o-C (L.g i o))) (h.change i)))
  rw [map_mul,← mul_sub]
  exact (scaled ..).trans_eq (by rw [abs_of_nonneg (Q.conditional_nonneg ..)])

end Menu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
