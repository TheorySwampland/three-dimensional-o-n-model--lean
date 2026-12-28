module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Chart

/-! The observed table supplies its own displacement. A uniform lower
bound on the first column absorbs the quadratic error and allows the
final estimate to use the observed displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ι → ℝ} {t : κ → ι} {y : ℕ → κ → X}

theorem column_bound (P : E →L[ℝ] F) (hp : BoundedCoeff l p) :
    BoundedCoeff l (column P p) :=
  centered_bounded (bounded_linear P hp)

theorem Translates.offset_bound (h : Translates l a x p q)
    (P : E →L[ℝ] F) (hp : BoundedCoeff l p) (ha : Tendsto a l (𝓝 0)) (hx : x =O[l] a) :
    offset P p q =O[l] a := by
  obtain ⟨m,hm⟩ := (h.column_origin P 1).exists
  simp only [pow_one] at hm
  have hu : jet (column P p) m x =O[l] a :=
    (centered_jet (bounded_linear P hp) (hx.trans_tendsto ha) m).trans hx.norm_left
  exact (hu.sub hm).congr_left fun _ => sub_sub_cancel _ _

theorem Translates.reverse_bound (h : Translates l a x p q)
    (P : E →L[ℝ] F) (hp : BoundedCoeff l p) (hs : Small l x w)
    (ha : a =O[l] scale x w 1) (hc : LowerBound l (column P p)) :
    a =O[l] scale (offset P p q) w 1 := by
  have ht := h.of_scale ha
  have hh : (fun i => jet (column P p) 1 x i - offset P p q i)
      =O[l] error x w 1 1 := by
    obtain ⟨m, hm, hi⟩ := ((eventually_ge_atTop 1).and (ht.column_origin P 2)).exists
    have hv := hi.trans (Secant.large_power hs (by decide : 1 < 2) (by decide : 1 ≤ 2))
    have he := ((column_bound P hp).tail hs.displacement hm).trans (hs.power 1 1)
    exact (hv.sub he).congr_left fun _ => sub_sub_sub_cancel_left _ _ _
  have hu := hc.inverse (column_bound P hp) (fun _ => centered_zero _) hs le_rfl hh
  have hw : w =O[l] scale (offset P p q) w 1 := by
    refine IsBigO.of_norm_eventuallyLE ?_
    filter_upwards [hs.nonneg] with i hi
    rw [scale, pow_one, Real.norm_of_nonneg hi]
    exact le_add_of_nonneg_left (norm_nonneg _)
  exact ha.trans ((hu.norm_left.add hw).congr_left fun i => by rw [scale, pow_one])

theorem Translates.column_values (h : Translates l a x p q) (P : E →L[ℝ] F)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (ha : Tendsto a l (𝓝 0)) (hx : Tendsto x l (𝓝 0)) (ht : Tendsto t b l)
    (hy : ∀ᶠ m in atTop, y m =O[b] (a ∘ t)) :
    Agree b (a ∘ t)
      ((fun _ => offset P p q ∘ t) + values (column P q ∘ t) y)
      (values (column P p ∘ t) ((fun _ => x ∘ t) + y)) := by
  have he := (h.values_at hp hq ha hx ht hy).linear P
  intro N
  filter_upwards [he N] with m hm
  refine hm.congr_left fun i => ?_
  let z := (x ∘ t) + y m
  change P (jet (q ∘ t) m (y m) i) - P (jet (p ∘ t) m z i) =
    P (Path.origin (q (t i)) - Path.origin (p (t i))) +
    jet (column P (q ∘ t)) m (y m) i - jet (column P (p ∘ t)) m z i
  rw [column_jet, column_jet]
  simp only [Function.comp_apply, map_sub]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
