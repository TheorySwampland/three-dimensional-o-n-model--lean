module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Packed

/-!
# Reading one pair in its radial space

With all other points outside a ball about the chosen center, the whole
kernel is a fixed linear functional of the state of the chosen pair.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function
open Current.SpinOne (spinState)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {B q t : ℝ} {C S : Type} [Fintype C] [Fintype S] [DecidableEq C]

omit [Fintype C] [Fintype S] in
theorem frame_congr (q : ℝ) (v : C → Point 2) (w : C → ℝ) (i : C) (t : ℝ) :
    offset S q v (update w i t) i = offset S q v w i := by
  funext k
  rcases k with ⟨c, b⟩ | s
  · simp only [offset, Sum.elim_inl, update_of_ne c.2]
  · rfl

omit [Fintype C] [Fintype S] in
private theorem ends_front (v : C → Point 2) (w : C → ℝ) (i : C) (x : C ⊕ S → Point 2)
    (t q : ℝ) (k : Fin 2) :
    q • (ends v (update w i t) x (slot S i (Sum.inl k)) - x (Sum.inl i)) =
      ![-((q * t) • v i), (q * t) • v i] k := by
  fin_cases k
  · change q • (x (Sum.inl i) + (sign false * update w i t i) • v i - x (Sum.inl i)) = _
    simp only [update_self, sign, Bool.false_eq_true, ite_false]
    change _ = -((q * t) • v i)
    module
  · change q • (x (Sum.inl i) + (sign true * update w i t i) • v i - x (Sum.inl i)) = _
    simp only [update_self, sign, ite_true]
    change _ = (q * t) • v i
    module

/-- One choice of all color orders. -/
private theorem word_active (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (hq : 0 < q) (ht : 0 < t) (ht' : q * t < 1)
    (v : C → Point 2) (w : C → ℝ) (l : S → Fin 2) (i : C) (hv : radius (v i) = 1)
    (x : C ⊕ S → Point 2) (he : Exterior (frame S q i x + offset S q v w i)) (s : C → Bool) :
    word K (labels s l) (ends v (update w i t) x) =
      q ^ (((2:ℕ) + Fintype.card (Rest C S i) : ℝ) * Δ) *
        ⟪state (magneticExtension K) Δ (if s i then ![0, 1] else ![1, 0])
          ![-((q * t) • v i), (q * t) • v i],
          outer K Δ (restLabels i (fun c => s c.val) l) (frame S q i x + offset S q v w i)⟫ := by
  have hc := magneticExtension_conformal hν hS h
  let e := slot S i
  let y := ends v (update w i t) x
  have hr (k : Rest C S i) : q • (y (e (Sum.inr k)) - x (Sum.inl i)) =
      (frame S q i x + offset S q v w i) k := by
    rw [frame_apply]
    simp only [y, e]
    rw [← frame_apply q v (update w i t) i x k, frame_congr, frame_apply]
  have hf : (fun k : Fin 2 => q • (y (e (Sum.inl k)) - x (Sum.inl i))) =
      ![-((q * t) • v i), (q * t) • v i] := funext fun k => ends_front v w i x t q k
  have hg : Good fun k : Fin 2 => q • (y (e (Sum.inl k)) - x (Sum.inl i)) := by
    rw [hf]
    exact pair_good hv (mul_pos hq ht) ht'
  have hr' : (fun k => q • (y (e (Sum.inr k)) - x (Sum.inl i))) =
      frame S q i x + offset S q v w i := funext hr
  have hd (k) : 1 < radius (q • (y (e (Sum.inr k)) - x (Sum.inl i))) := by
    rw [hr]
    exact he.2 k
  have hj : Injective fun k => y (e (Sum.inr k)) := by
    intro a b hab
    refine he.1 ?_
    rw [← hr, ← hr]
    exact congrArg (fun p => q • (p - x (Sum.inl i))) hab
  have hw := word_inner hc h.primary hq (x (Sum.inl i))
    (fun k : Fin 2 => labels s l (e (Sum.inl k))) (x := fun k => y (e (Sum.inl k)))
    (fun k => labels s l (e (Sum.inr k))) hg hj hd
  have hi : Injective y := by
    have hs : Injective (Sum.elim (fun k : Fin 2 => y (e (Sum.inl k))) fun k => y (e (Sum.inr k))) := by
      have h₁ := elim_injective hg.2.2 hg.1 (hr' ▸ he.1) hd
      intro a b hab
      refine h₁ ?_
      have h₂ (a) : Sum.elim (fun k : Fin 2 => q • (y (e (Sum.inl k)) - x (Sum.inl i)))
          (fun k => q • (y (e (Sum.inr k)) - x (Sum.inl i))) a =
          q • (Sum.elim (fun k : Fin 2 => y (e (Sum.inl k))) (fun k => y (e (Sum.inr k))) a -
            x (Sum.inl i)) := by cases a <;> rfl
      rw [h₂, h₂, hab]
    have he' : Sum.elim (fun k : Fin 2 => y (e (Sum.inl k))) (fun k => y (e (Sum.inr k))) =
        y ∘ e := by funext a; cases a <;> rfl
    rw [he'] at hs
    exact (Equiv.injective_comp e y).mp hs
  have hl : (fun k : Fin 2 => labels s l (e (Sum.inl k))) = if s i then ![0, 1] else ![1, 0] := by
    funext k
    fin_cases k <;> cases hsi : s i <;> simp [labels, e, slot, color, hsi]
  have hl' : (fun k => labels s l (e (Sum.inr k))) = restLabels i (fun c => s c.val) l := by
    funext k
    rcases k with ⟨c, b⟩ | a <;> rfl
  rw [hf, hr', hl, hl'] at hw
  rw [← word_congr (permutes_of_conformal hc) hi e]
  refine Eq.trans ?_ hw
  rw [← hl, ← hl']
  congr 1 <;> funext a <;> cases a <;> rfl

/-- The kernel is linear in the state of the active pair. -/
theorem packed_active (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (hq : 0 < q) (ht : 0 < t) (ht' : q * t < 1)
    (B : ℝ) (v : C → Point 2) (w : C → ℝ) (l : S → Fin 2) (i : C) (hv : radius (v i) = 1)
    (x : C ⊕ S → Point 2) (he : Exterior (frame S q i x + offset S q v w i)) :
    packed K Δ B v (update w i t) l x =
      ⟪exteriorVector K Δ B q v w l i x, spinState (magneticExtension K) Δ B (q * t) (v i)⟫ := by
  let Q := q ^ (((2:ℕ) + Fintype.card (Rest C S i) : ℝ) * Δ)
  let E := fun b : Bool => state (magneticExtension K) Δ (if b then ![0, 1] else ![1, 0])
    ![-((q * t) • v i), (q * t) • v i]
  let V := fun s : {c : C // c ≠ i} → Bool =>
    outer K Δ (restLabels i s l) (frame S q i x + offset S q v w i)
  let g := fun (b : Bool) (s : {c : C // c ≠ i} → Bool) =>
    sign b * (∏ c, sign (s c)) * (Q * ⟪E b, V s⟫)
  have hg (s : C → Bool) : (∏ c, sign (s c)) * word K (labels s l) (ends v (update w i t) x) =
      g (s i) (fun c => s c.val) := by
    rw [word_active hν hS h hq ht ht' v w l i hv x he s,
      Fintype.prod_eq_mul_prod_subtype_ne (fun c => sign (s c)) i]
  have hs : (∑ s : C → Bool, (∏ c, sign (s c)) * word K (labels s l) (ends v (update w i t) x)) =
      ∑ s, (g true s + g false s) := by
    refine (Finset.sum_congr rfl fun s _ => hg s).trans ?_
    refine ((Equiv.funSplitAt i Bool).sum_comp
      (fun p : Bool × ({c : C // c ≠ i} → Bool) => g p.1 p.2)).trans ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  have hp : (∏ c, strength Δ B (update w i t c)) =
      strength Δ B t * ∏ c : {c : C // c ≠ i}, strength Δ B (w c.val) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, update_self]
    congr 1
    exact Finset.prod_congr rfl fun c _ => by rw [update_of_ne c.2]
  have hu : spinState (magneticExtension K) Δ B (q * t) (v i) =
      strength Δ B (q * t) • (E true - E false) := rfl
  rw [packed, hs, hp, hu, exteriorVector, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_right, ← strength_mul Δ B hq ht,
    Finset.prod_mul_distrib]
  simp only [g, sign, ite_true, Bool.false_eq_true, ite_false]
  rw [real_inner_comm (E true), real_inner_comm (E false)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
