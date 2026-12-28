module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Agree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Cylinder

/-! Read a finite detector on each of the two actual laws. Translation
of individual cylinder probabilities gives all orders of the detector
drift. For adjacent origins the interior estimate suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {A : Type*} [Fintype A] {u v : Reference.Expansion ι A X}

open scoped Classical

theorem detector_bound (D : Reference.Detector A X)
    (hu : ∀ w, BoundedCoeff l (u D.sites w)) :
    BoundedCoeff l (D.series u) := by
  intro n
  unfold Reference.Detector.series
  exact IsBigO.fun_sum (s := univ) (A := fun w i =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (D.test w)).compContinuousMultilinearMap
      (u D.sites w i n)) fun w _ =>
        bounded_linear ((ContinuousLinearMap.id ℝ ℝ).smulRight (D.test w)) (hu w) n

theorem detector (D : Reference.Detector A X)
    (hu : ∀ w, BoundedCoeff l (u D.sites w)) (hv : ∀ w, BoundedCoeff l (v D.sites w))
    (h : ∀ w, Translates l a x (u D.sites w) (v D.sites w))
    (ha : PositiveScale l a) (hx : Tendsto x l (𝓝 0)) :
    Translates l a x (D.series u) (D.series v) := by
  refine Translates.of_evaluation (detector_bound D hu) (detector_bound D hv) ha hx ?_
  intro y hy N
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  let z := fun i : ι × X => x i.1 + y i
  have hw (w : ↥D.sites → A) := (h w).evaluate (hu w) (hv w) ha.zero hx ht
    (y := fun _ => y) (Eventually.of_forall fun _ => hy) N
  filter_upwards [eventually_all.mpr hw] with m hm
  have hs : (fun i => ∑ w, (jet (v D.sites w ∘ Prod.fst) m y i -
      jet (u D.sites w ∘ Prod.fst) m z i) • D.test w)
      =O[l ×ˢ ⊤] fun i => a i.1 ^ N := by
    refine IsBigO.fun_sum (A := fun w i => (jet (v D.sites w ∘ Prod.fst) m y i -
      jet (u D.sites w ∘ Prod.fst) m z i) • D.test w) ?_
    exact fun w _ => (((ContinuousLinearMap.id ℝ ℝ).smulRight (D.test w)).isBigO_comp _ _).trans
      (hm w)
  refine hs.congr_left fun i => ?_
  change _ = jet (D.series (fun S j => v S j ∘ Prod.fst)) m y i -
    jet (D.series (fun S j => u S j ∘ Prod.fst)) m z i
  rw [D.jet_series, D.jet_series, ← sum_sub_distrib]
  simp only [sub_smul]

theorem Translates.sub (h : Translates l a x p q) {p' q' : Family ι X E}
    (h' : Translates l a x p' q')
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (hp' : BoundedCoeff l p') (hq' : BoundedCoeff l q')
    (ha : PositiveScale l a) (hx : Tendsto x l (𝓝 0)) :
    Translates l a x (p-p') (q-q') := by
  refine Translates.of_evaluation (bounded_sub hp hp') (bounded_sub hq hq') ha hx ?_
  intro y hy N
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  have hh (m : ℕ) : (fun _ : ℕ => y) m =O[l ×ˢ ⊤] (a ∘ Prod.fst) := hy
  filter_upwards [h.evaluate hp hq ha.zero hx ht (Eventually.of_forall hh) N,
    h'.evaluate hp' hq' ha.zero hx ht (Eventually.of_forall hh) N] with m hm hn
  refine (hm.sub hn).congr_left fun z => ?_
  rw [sub_sub_sub_comm]
  simp only [jet_eq_sum, term, Function.comp_apply, Pi.sub_apply,
    FormalMultilinearSeries.sub_apply, _root_.sub_apply, sum_sub_distrib]

theorem drift (D : Reference.Detector A X)
    {u₀ u₁ v₀ v₁ : Reference.Expansion ι A X}
    (hu₀ : ∀ w, BoundedCoeff l (u₀ D.sites w)) (hu₁ : ∀ w, BoundedCoeff l (u₁ D.sites w))
    (hv₀ : ∀ w, BoundedCoeff l (v₀ D.sites w)) (hv₁ : ∀ w, BoundedCoeff l (v₁ D.sites w))
    (h₀ : ∀ w, Translates l a x (u₀ D.sites w) (v₀ D.sites w))
    (h₁ : ∀ w, Translates l a x (u₁ D.sites w) (v₁ D.sites w))
    (ha : PositiveScale l a) (hx : Tendsto x l (𝓝 0)) :
    Translates l a x (D.series u₁ - D.series u₀) (D.series v₁ - D.series v₀) :=
  (detector D hu₁ hv₁ h₁ ha hx).sub (detector D hu₀ hv₀ h₀ ha hx)
    (detector_bound D hu₁) (detector_bound D hv₁)
    (detector_bound D hu₀) (detector_bound D hv₀) ha hx

theorem adjacent (D : Reference.Detector A X)
    {J K : Type*} {d : ℕ → J → ι → ℝ} {r : ℕ → K → ι → ℝ}
    {u₀ u₁ : Reference.Expansion ι A X} {t₀ t₁ : ι → Reference.Table A}
    {f g : Family ι X X}
    (ha : PositiveScale l a) (hi : ∀ᶠ m in atTop, Interior l a m (d m) (r m))
    (h₀ : Tests l x t₀ u₀ d D.sites) (h₁ : Tests l x t₁ u₁ d D.sites)
    (hf : ∀ᶠ i in l, f i = D.series u₁ i - D.series u₀ i)
    (hg : ∀ᶠ i in l, origin (g i) = D.eval (t₁ i) - D.eval (t₀ i)) :
    Agree l a (values f (fun _ => x)) (fun _ i => origin (g i)) := by
  have hv := D.readout (h₀.accurate ha hi) (Eventually.of_forall fun _ => rfl)
  have hu := D.readout (h₁.accurate ha hi) (Eventually.of_forall fun _ => rfl)
  intro N
  filter_upwards [hv N, hu N] with m hm hn
  refine (hn.sub hm).congr' ?_ EventuallyEq.rfl
  filter_upwards [hf, hg] with s hs ht
  simp only [values, jet_eq_sum, term, hs, ht, FormalMultilinearSeries.sub_apply,
    _root_.sub_apply, sum_sub_distrib, sub_sub_sub_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
