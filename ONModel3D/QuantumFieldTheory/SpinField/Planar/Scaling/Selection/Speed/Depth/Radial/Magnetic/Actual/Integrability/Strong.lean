module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Tilt
import Mathlib.Tactic.Positivity

/-! Uniform small-test bounds at all precisions on a moving strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

abbrev Rows (A X : Type) (S : ℕ → ℕ) := ∀ s, X → ℕ → Reverse.Row A (S s)

open Filter Finset Reference
open Meet.Green (discount discount_pos)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {l : Filter ℕ} {N R S : ℕ → ℕ}
    {p q : ℕ → ℕ → Letters A} {V W : Rows A X S}

def Strong (l : Filter ℕ) (R N : ℕ → ℕ) (q : ℕ → ℕ → Letters A) (V : Rows A X S) : Prop :=
  ∃ u : ℕ, ∀ t : ℕ, ∃ k d : ℕ, 2 ≤ k ∧ ∀ γ > (0:ℝ),
    ∃ C > (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i < N s,
      Fine (q s i) k d t u (C*discount γ (i-R s)) (V s x i)

namespace Strong

theorem zero : Strong (X := X) l R N q (fun s _ _ => (0 : Reverse.Row A (S s))) := by
  exact ⟨0,fun _ => ⟨2,0,le_rfl,fun _ _ => ⟨1,one_pos,
    .of_forall fun _ _ _ _ _ => Fine.zero (mul_nonneg zero_le_one (discount_pos _ _).le)⟩⟩⟩

theorem add (h : Strong l R N q V) (g : Strong l R N q W) :
    Strong l R N q (fun s x j => V s x j + W s x j) := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,g⟩ := g
  refine ⟨max u v,fun t => ?_⟩
  obtain ⟨k,d,hk,h⟩ := h t
  obtain ⟨j,e,_,g⟩ := g t
  refine ⟨max k j,max d e,hk.trans (le_max_left _ _),fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ
  obtain ⟨B,hB,g⟩ := g γ hγ
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [h,g] with s hs gs x hx i hi
  rw [add_mul]
  exact ((hs x hx i hi).mono (mul_nonneg hC.le (discount_pos _ _).le) (le_max_left _ _)
    (le_max_left _ _) (le_max_left _ _) le_rfl).add
    ((gs x hx i hi).mono (mul_nonneg hB.le (discount_pos _ _).le) (le_max_right _ _)
      (le_max_right _ _) (le_max_right _ _) le_rfl)

theorem scale (h : Strong l R N q V) (c : ℝ) :
    Strong l R N q (fun s x i => c • V s x i) := by
  obtain ⟨u,h⟩ := h
  refine ⟨u,fun t => ?_⟩
  obtain ⟨k,d,hk,h⟩ := h t
  refine ⟨k,d,hk,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ
  refine ⟨|c| * C+1,by positivity,?_⟩
  filter_upwards [h] with s hs x hx i hi
  have := discount_pos γ ((i:ℤ)-R s)
  refine ((hs x hx i hi).scale c).mono (by positivity) le_rfl le_rfl le_rfl ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) this.le

theorem sum {I : Type} {J : Finset I} {U : I → Rows A X S}
    (h : ∀ j ∈ J, Strong l R N q (U j)) :
    Strong l R N q (fun s x i => ∑ j ∈ J, U j s x i) := by
  induction J using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Strong.zero (X := X) (S := S) (l := l)
      (R := R) (N := N) (q := q))
  | @insert i J hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem shift (h : Strong l R (fun s => N s+1) q V) :
    Strong l R N (fun s i => q s (i+1)) (fun s x i => V s x (i+1)) := by
  obtain ⟨u,h⟩ := h
  refine ⟨u,fun t => ?_⟩
  obtain ⟨k,d,hk,h⟩ := h t
  refine ⟨k,d,hk,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ
  refine ⟨C*exp γ,by positivity,?_⟩
  filter_upwards [h] with s hs x hx i hi
  refine (hs x hx (i+1) (Nat.succ_lt_succ hi)).mono
    (mul_nonneg hC.le (discount_pos _ _).le) le_rfl le_rfl le_rfl ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Jet.next_weight hγ.le _ _) hC.le

theorem average (hq : ∀ s i T x, 0 < entries (q s i) T x) :
    Strong (X := X) l R N q (fun s _ i => Update.average (hq s i) (S s)) := by
  refine ⟨0,fun t => ⟨2,0,le_rfl,fun γ hγ => ⟨1,one_pos,
    .of_forall fun s _ _ i _ => ?_⟩⟩⟩
  refine (Fine.average _ _ _).mono zero_le_one le_rfl le_rfl le_rfl ?_
  rw [one_mul,discount]
  exact Real.one_le_exp_iff.mpr (by positivity)

end Strong

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
