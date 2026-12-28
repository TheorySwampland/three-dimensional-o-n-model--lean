module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Move

/-! # Propagation of positivity from a single reflected pair

The unit axial square is tested on the sum of all endpoint vectors.
The displacement of each endpoint generates a cyclic space. The closed
set of segment parameters where every quadratic test is nonnegative
is open by simultaneous Taylor truncation on these cyclic spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Jet

open Grading.Shift

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {V : Submodule ℝ E} {F : Space → Form E} {a : Space} {L : Space → Module.End ℝ E}

/-- The matrix-valued reflection inequality for arbitrary real polarizations. -/
def Positive (V : Submodule ℝ E) (F : Space → Form E) (a : Space) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Space), (∀ i, 0 < ⟪a,x i⟫_ℝ) →
    ∀ X : Fin n → E, (∀ i, X i ∈ V) →
      0 ≤ ∑ i, ∑ j, F (x i + turn a (x j)) (X i) (X j)

theorem Moves.positive (h : Moves V F a L) (ha : ‖a‖ = 1)
    (hp : ∀ X ∈ V, 0 ≤ F a X X) : Positive V F a := by
  intro n x hx X hX
  let d i := x i - (1/2:ℝ) • a
  let W i := orbit (L (d i)) (X i)
  have hw (i) : W i ≤ V := orbit_le (hX i) (h.stable _)
  let D := (i : Fin n) → ↥(W i)
  let f (t : Segment) (Y : D) :=
    ∑ i, ∑ j, F (point a (x i) (x j) t) (Y i) (Y j)
  have hc (Y : D) : Continuous (fun t => f t Y) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have he : Continuous (point a (x i) (x j)) := by unfold point tip; fun_prop
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (h.continuous _ (hw i (Y i).property) _ (hw j (Y j).property)
      _ (point_ne ha (hx i) (hx j) t)).comp he.continuousAt
  have hm (s : Segment) : ∀ᶠ t in 𝓝 s, ∀ Y, ∃ Z : ℕ → D,
      Tendsto (fun n => f s (Z n)) atTop (𝓝 (f t Y)) := by
    have ht : Tendsto (fun t : Segment => (t:ℝ)-s) (𝓝 s) (𝓝 0) := by
      simpa using (continuous_subtypeVal.tendsto s).sub_const (s:ℝ)
    have he (i j : Fin n) := ht.eventually (h.move _ (hX i) _ (hX j)
      (d i) (d j) _ (point_ne ha (hx i) (hx j) s))
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with t hh
    intro Y
    refine ⟨fun k i => ⟨trunc (((t:ℝ)-s) • L (d i)) k (Y i),trunc_mem _ _ (Y i).property⟩,
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_⟩
    have hu := hh i j _ (Y i).property _ (Y j).property
    rw [point_step _ _ _ s t]
    exact hu
  have h₀ (Y : D) : 0 ≤ f start Y := by
    have hs := hp (∑ i, (Y i : E)) (V.sum_mem fun i _ => hw i (Y i).property)
    simp only [map_sum, LinearMap.sum_apply] at hs
    rw [Finset.sum_comm] at hs
    simpa only [f,point_start ha] using hs
  have h₁ := propagate f hc hm h₀ (fun i => ⟨X i,orbit_mem _ _⟩)
  simpa only [f,point_finish] using h₁

theorem Positive.gram (h : Positive V F a) {X : E} (hX : X ∈ V) :
    Gram a (fun z => F z X X) := by
  intro n x hx w
  refine (h n x hx (fun i => w i • X) (fun i => V.smul_mem _ hX)).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

end Jet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
