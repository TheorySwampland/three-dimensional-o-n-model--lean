module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay.Interval

/-! Inserting a mark inside one holding time consumes exactly the
corresponding part of the remaining local time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay

open MeasureTheory NonGaussian Bridge Bridge.Chain Set
open scoped ENNReal Classical

private theorem triangle (F : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry F)) (R : ℝ) :
    (∫⁻ s in Ioo 0 R, ∫⁻ t in Ioo 0 s, F s t) =
      ∫⁻ t in Ioo 0 R, ∫⁻ s in Ioo t R, F s t := by
  let A (s t : ℝ) := if t < s then F s t else 0
  have hm : Measurable (Function.uncurry A) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hf measurable_const
  refine Eq.trans ?_ ((lintegral_lintegral_swap (μ := volume.restrict (Ioo 0 R))
    (ν := volume.restrict (Ioo 0 R)) (f := A) hm.aemeasurable).trans ?_)
  · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have he : A s = (Iio s).indicator (F s) := by funext t; simp [A,Set.indicator]
    rw [he,setLIntegral_indicator measurableSet_Iio]
    rw [show Iio s ∩ Ioo 0 R = Ioo 0 s by
      ext t
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hs.2⟩⟩]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have he : (fun s => A s t) = (Ioi t).indicator (fun s => F s t) := by
    funext s
    simp [A,Set.indicator]
  rw [he,setLIntegral_indicator measurableSet_Ioi]
  rw [show Ioi t ∩ Ioo 0 R = Ioo t R by
    ext s
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ht.1.trans h.1,h.2⟩⟩]

variable {I : Type} [DecidableEq I] {F G : Reading I} {Y : Finset I}
    {h : (I → ℝ) → ℝ} {m : ℝ} {i : I}

theorem mono (u : List I) (p : I → ℝ) (hf : ∀ t, F t ≤ G t) :
    integrate u F p ≤ integrate u G p := by
  induction u generalizing p with
  | nil => exact hf p
  | cons i u ih =>
    simp only [integrate,primitive]
    exact lintegral_mono fun _ => ih _

theorem swap (u : List I) {K : ℝ → Reading I} (hk : Measurable (Function.uncurry K))
    (p : I → ℝ) (a b : ℝ) :
    (∫⁻ s in Ioo a b, integrate u (K s) p) =
      integrate u (fun t => ∫⁻ s in Ioo a b, K s t) p := by
  induction u generalizing p with
  | nil => rfl
  | cons i u ih =>
    have hu : Measurable fun z : ℝ × ℝ => integrate u (K z.1) (Function.update p i z.2) :=
      measurable_integrate' u (F := fun z : ℝ × ℝ => K z.1)
        (hk.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        ((measurable_change i p).comp measurable_snd)
    simp only [integrate,primitive]
    rw [lintegral_lintegral_swap (f := fun s t => integrate u (K s) (Function.update p i t))
      hu.aemeasurable]
    exact lintegral_congr fun _ => ih _

def sample (Y : Finset I) (m : ℝ) (h : (I → ℝ) → ℝ) (F : Reading I) (q : I → ℝ) : Reading I :=
  fun t => if h t-m ≤ Marked.stay Y q ∧ Marked.stay Y q ≤ h t then F t else 0

def reserve (Y : Finset I) (m : ℝ) (h : (I → ℝ) → ℝ) (F : Reading I) (q : I → ℝ) : Reading I :=
  fun t => left m (h t) (Marked.stay Y q) * F t

omit [DecidableEq I] in
theorem measurable_sample (Y : Finset I) (m : ℝ) (hh : Measurable h) (hf : Measurable F) :
    Measurable (Function.uncurry (sample Y m h F)) := by
  have h₁ : Measurable fun z : (I → ℝ) × (I → ℝ) => h z.2 := hh.comp measurable_snd
  have h₂ : Measurable fun z : (I → ℝ) × (I → ℝ) => Marked.stay Y z.1 :=
    (measurable_stay Y).comp measurable_fst
  exact Measurable.ite ((measurableSet_le (h₁.sub measurable_const) h₂).inter
    (measurableSet_le h₂ h₁)) (hf.comp measurable_snd) measurable_const

omit [DecidableEq I] in
theorem measurable_reserve (Y : Finset I) (m : ℝ) (hh : Measurable h) (hf : Measurable F) :
    Measurable (Function.uncurry (reserve Y m h F)) := by
  unfold reserve left Function.uncurry
  exact (measurable_const.min ((hh.comp measurable_snd).sub
    ((measurable_stay _).comp measurable_fst))).ennreal_ofReal.mul (hf.comp measurable_snd)

theorem debit (hi : i ∈ Y) (m : ℝ) (hh : Measurable h) (hf : Measurable F)
    (u : List I) (q : I → ℝ) :
    primitive i (fun p => integrate (i::u) (sample Y m h F p) p) q +
      primitive i (fun p => integrate u (reserve Y m h F p) p) q ≤
    integrate (i::u) (reserve Y m h F q) q := by
  let K (s : ℝ) := sample Y m h F (Function.update q i s)
  have hk : Measurable (Function.uncurry K) :=
    (measurable_sample Y m hh hf).comp
      (((measurable_change i q).comp measurable_fst).prodMk measurable_snd)
  have hu : Measurable fun z : ℝ × ℝ => integrate u (K z.1) (Function.update q i z.2) :=
    measurable_integrate' u (F := fun z : ℝ × ℝ => K z.1)
      (hk.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      ((measurable_change i q).comp measurable_snd)
  have hr : Measurable fun t => integrate u (reserve Y m h F (Function.update q i t))
      (Function.update q i t) :=
    measurable_integrate' u (F := fun t => reserve Y m h F (Function.update q i t))
      ((measurable_reserve Y m hh hf).comp
        (((measurable_change i q).comp measurable_fst).prodMk measurable_snd))
      (measurable_change i q)
  simp only [integrate,primitive,Function.update_self,Function.update_idem]
  rw [triangle (fun s t => integrate u (K s) (Function.update q i t)) hu,
    ← lintegral_add_right _ hr]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  have hm : Measurable fun a => ∫⁻ s in Ioo t (q i), K s a :=
    (hk.comp measurable_swap).lintegral_prod_right'
  rw [swap u hk,← integrate_add u hm]
  refine mono _ _ fun a => ?_
  simp only [K,sample,reserve,stay_change hi]
  exact interval m (h a) (Marked.stay Y q) ht.2.le (F a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay
end
