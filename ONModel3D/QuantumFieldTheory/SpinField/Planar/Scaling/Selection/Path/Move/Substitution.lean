module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Step

/-! A single analytic field at two moving tables admits a bounded
secant in the table difference. This is the substitution property
needed to replace the raw table by its correction in both controls.
The proof uses a vertical increment on the product space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {W : E → F} {U : FormalMultilinearSeries ℝ E F} {c : E}

open Secant Lift

private theorem compare_field {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q : Family ι V E} {y : ℕ → ι → X} {z : ℕ → ι → V}
    (h : HasFPowerSeriesAt W U c) (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (hp₀ : Tendsto (fun i => origin (p i)) l (𝓝 c))
    (hq₀ : Tendsto (fun i => origin (q i)) l (𝓝 c))
    (ha : Tendsto a l (𝓝 0)) (hy : ∀ᶠ m in atTop, y m =O[l] a)
    (hz : ∀ᶠ m in atTop, z m =O[l] a)
    (he : ∀ m, 1 ≤ m → ∀ i, values p y m i = values q z m i) :
    Agree l a (values (fun i => substitute U c (p i)) y)
      (values (fun i => substitute U c (q i)) z) := by
  refine (values_field h hp hp₀ ha hy).trans (Agree.trans ?_ (values_field h hq hq₀ ha hz).symm)
  intro N
  filter_upwards [eventually_ge_atTop 1] with m hm
  simp only [he m hm, sub_self]
  exact isBigO_zero _ _

omit [CompleteSpace F] in
private theorem vertical_product {A : Family ι (X × E) ((X × E) →L[ℝ] F)}
    (hA : BoundedCoeff l A) (hp : BoundedCoeff l p)
    (ha : Tendsto a l (𝓝 0)) (hx : x =O[l] a) :
    Agree l a (values (Series.apply A (rise p)) (fun _ i => (x i,0)))
      (values (Series.apply (sectionMap A) p) (fun _ => x)) := by
  let Y := fun _ : ℕ => fun i => (x i,(0:E))
  have hY : ∀ᶠ m in atTop, Y m =O[l] a := Eventually.of_forall fun _ =>
    ((ContinuousLinearMap.inl ℝ X E).isBigO_comp _ _).trans hx
  have hx' : ∀ᶠ m in atTop, (fun _ : ℕ => x) m =O[l] a := Eventually.of_forall fun _ => hx
  refine (values_action hA (rise_bound hp) ha hY).trans (Agree.trans ?_
    (values_action (section_bound hA) hp ha hx').symm)
  refine Agree.eq fun m => Eventually.of_forall fun i => ?_
  simp only [values, rise_jet, section_jet, Y]

private theorem moved_base (p q : Family ι X E) (y : ι → X)
    {m : ℕ} (hm : 1 ≤ m) (i : ι) :
    let z := fun s => (y s,(0:E))
    jet (base q) m (z + jet (rise (p-q)) m z) i = jet p m y i := by
  intro z
  rw [base_jet _ _ hm, Pi.add_apply, rise_jet]
  have he : (fun j => ((z + jet (rise (p-q)) m z) j).1) = y := by
    funext j
    rw [Pi.add_apply, rise_jet]
    exact add_zero _
  rw [he]
  change jet q m y i + (0 + jet (p-q) m y i) = _
  rw [zero_add]
  change values q (fun _ => y) m i + values (p-q) (fun _ => y) m i =
    values p (fun _ => y) m i
  rw [values_sub, Pi.sub_apply, Pi.sub_apply, add_sub_cancel]

theorem analytic_secant
    (h : HasFPowerSeriesAt W U c) (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (hp₀ : Tendsto (fun i => origin (p i)) l (𝓝 c))
    (hq₀ : Tendsto (fun i => origin (q i)) l (𝓝 c))
    (ha : PositiveScale l a) (ho : (fun i => origin ((p-q) i)) =O[l] a) :
    ∃ B : Family ι X (E →L[ℝ] F), Factor l a
      ((fun i => substitute U c (p i)) - (fun i => substitute U c (q i))) (p-q) B := by
  let D := rise (p-q)
  let G := fun i => substitute U c (base q i)
  let A := slope G D a
  have hd := bounded_sub hp hq
  have hD : BoundedCoeff l D := rise_bound hd
  have hD₀ : (fun i => origin (D i)) =O[l] a :=
    ((ContinuousLinearMap.inr ℝ X E).isBigO_comp _ _).trans ho
  have hb := base_bound hq
  have hb₀ : Tendsto (fun i => origin (base q i)) l (𝓝 c) :=
    hq₀.congr fun i => (base_origin _ _).symm
  obtain ⟨_,hw⟩ := h
  have hG : BoundedCoeff l G := bounded_substitute hw hb hb₀
  have hA : BoundedCoeff l A := slope_bound hG (Order.one hD hD₀) ha.zero
  have hn := ha.pos.mono fun _ hi => hi.le
  have hs : Step l a G D (Series.apply A D) :=
    fun _ hy m N => Secant.evaluate hG hD hD₀ ha.zero hn tendsto_fst hy m N
  have hB := section_bound hA
  refine ⟨sectionMap A,(factor_iff_close hn).mpr ⟨hB,close_values
    (bounded_sub (bounded_substitute hw hp hp₀) (bounded_substitute hw hq hq₀))
    (apply_bounded hB hd) ha ?_⟩⟩
  intro y hy
  let t := (Prod.fst : ι × X → ι)
  have ht : Tendsto t (l ×ˢ ⊤) l := tendsto_fst
  have h₀ := ha.zero.comp ht
  let Y := fun _ : ℕ => fun i => (y i,(0:E))
  let Z := Y + values (D ∘ t) Y
  have hy' : ∀ᶠ m in atTop, (fun _ : ℕ => y) m =O[l ×ˢ ⊤] (a ∘ t) :=
    Eventually.of_forall fun _ => hy
  have hY : ∀ᶠ m in atTop, Y m =O[l ×ˢ ⊤] (a ∘ t) := Eventually.of_forall fun _ =>
    ((ContinuousLinearMap.inl ℝ X E).isBigO_comp _ _).trans hy
  have hZ : ∀ᶠ m in atTop, Z m =O[l ×ˢ ⊤] (a ∘ t) :=
    (hY.and (values_bound (bounded_reindex hD ht) h₀
      (hD₀.comp_tendsto ht) hY)).mono fun _ hi => hi.1.add hi.2
  have h₁ := step_values hs hG hD hD₀ ha ht h₀ (isBigO_refl _ _) hY
  have h₂ := compare_field hw.hasFPowerSeriesAt (bounded_reindex hb ht)
    (bounded_reindex hp ht) (hb₀.comp ht) (hp₀.comp ht) h₀ hZ hy'
    (fun m hm i => moved_base (p ∘ t) (q ∘ t) y hm i)
  have h₃ := compare_field hw.hasFPowerSeriesAt (bounded_reindex hb ht)
    (bounded_reindex hq ht) (hb₀.comp ht) (hq₀.comp ht) h₀ hY hy' (by
      intro m hm i
      change jet (base (q ∘ t)) m (Y m) i = jet (q ∘ t) m y i
      rw [base_jet _ _ hm]
      exact add_zero _)
  have h₄ := vertical_product (bounded_reindex hA ht) (bounded_reindex hd ht) h₀ hy
  have he := (h₁.trans h₂).sub h₃
  change Agree (l ×ˢ ⊤) (a ∘ t)
    (values (G ∘ t) Y + values (Series.apply A D ∘ t) Y - values (G ∘ t) Y) _ at he
  rw [add_sub_cancel_left] at he
  change Agree (l ×ˢ ⊤) (a ∘ t)
    (values ((fun i => substitute U c (p (t i))) - (fun i => substitute U c (q (t i))))
      (fun _ => y)) _
  rw [values_sub]
  exact he.symm.trans h₄

theorem substitute_modulo {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : Family ι X Y}
    (h : HasFPowerSeriesAt W U c) (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (hq₀ : Tendsto (fun i => origin (q i)) l (𝓝 c))
    (ha : PositiveScale l a) (ho : (fun i => origin (u i)) =O[l] a)
    (he : Modulo l a u p q) :
    Modulo l a u (fun i => substitute U c (p i)) (fun i => substitute U c (q i)) := by
  have hn := ha.pos.mono fun _ hi => hi.le
  obtain ⟨K,hK⟩ := factor_iff.mp ((Modulo.iff_multiple hn).mp he)
  have hb : (fun i => origin (K i)) =O[l] fun _ => (1:ℝ) := by
    simpa only [pow_zero] using! hK.bounded.term_le 0 (fun _ => (0:X))
  have hi := apply_bound hb ho
  have hj := hK.zero hn 1
  simp only [one_mul] at hi
  simp only [pow_one] at hj
  have hh : (fun i => origin ((p-q) i)) =O[l] a :=
    (hj.add hi).congr_left fun _ => sub_add_cancel _ _
  have hp₀ : Tendsto (fun i => origin (p i)) l (𝓝 c) := by
    have ht := (he.origin_limit hn ha.zero (ho.trans_tendsto ha.zero)).add hq₀
    simpa only [sub_add_cancel,zero_add] using! ht
  obtain ⟨B,hB⟩ := analytic_secant h hp hq hp₀ hq₀ ha hh
  have hx : Modulo l a (p-q) (fun i => substitute U c (p i)) (fun i => substitute U c (q i)) :=
    ⟨B,(factor_iff_close hn).mp hB⟩
  exact hx.replace (by rw [Modulo, sub_zero]; exact he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
