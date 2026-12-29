module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Grid

/-! Remove the time masks on the original lattice with its two-point
weight. The lattice limit precedes removal of the masks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Filter MeasureTheory Critical QFTInfra.Foundation Uniqueness
open Critical.Interaction (Kernel)
open NonGaussian (betaChi)
open Current.Lattice.Unique (Within)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Fixed (IsBoundedObservable)
open Bridge.Outward (word mixed rescale)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {ι : Type} {l : Filter ι} {j : ι → ℕ} {d : ℕ} {c C : ℝ} {K : Kernel 2}
    {Z : ι → Reading} {L : ℕ} {a w b : ℝ} {e : Fin 3} {f : RealTest} {q : Fin 2}

/-- Each cap has the same square price, for every compact window in it. -/
def HalfPrice (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (d : ℕ) (c C : ℝ) (Z : ι → Reading) : Prop :=
  ∀ v q (f : RealTest), HasCompactSupport ⇑f → tsupport ⇑f ⊆ half d v →
    ∀ n, ∀ᶠ i in l,
      energy (tilt (Z i)) (fun σ => sample h c (j i) σ (componentTest (N := 2) q f)) n ≤
        Real.sqrt (C * energy vacuum (fun σ => sample h c (j i) σ (componentTest (N := 2) q f)) (2*n))

private theorem finite_sum {Ω I α : Type*} [MeasurableSpace Ω] [Fintype α]
    {μ : I → Measure Ω} {t : Filter I} {X : α → I → Ω → ℝ}
    (hm : ∀ i, IsFiniteMeasure (μ i)) (hX : ∀ a, Vanishes t μ (X a)) :
    Vanishes t μ (fun i => ∑ a, X a i) := by
  classical
  have he (s : Finset α) : Vanishes t μ (fun i => ∑ a ∈ s, X a i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using Vanishes.zero (l := t) hm
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hX a).add ih
  exact he Finset.univ

private theorem bounded_sum {Ω I α : Type*} [MeasurableSpace Ω] [Fintype α]
    {μ : I → Measure Ω} {t : Filter I} {X : α → I → Ω → ℝ}
    (hm : ∀ i, IsFiniteMeasure (μ i)) (hb : ∃ C : ℝ, ∀ᶠ i in t, (μ i Set.univ).toReal ≤ C)
    (hX : ∀ a, Bounded t μ (X a)) : Bounded t μ (fun i => ∑ a, X a i) := by
  classical
  have hzero : Bounded t μ (fun _ => 0) := (Vanishes.zero hm).bounded hb
  have he (s : Finset α) : Bounded t μ (fun i => ∑ a ∈ s, X a i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hzero
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hX a).add ih
  exact he Finset.univ

private theorem eval_sum (ω : Field 2) (q : Fin 2) (F : Face → RealTest) :
    ω (componentTest (N := 2) q (∑ v, F v)) = ∑ v, ω (componentTest (N := 2) q (F v)) := by
  let P : RealTest →L[ℝ] SpinTest 2 := SchwartzMap.postcompCLM
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single q (1:ℝ) : SpinSpace 2))
  change ω (P (∑ v, F v)) = ∑ v, ω (P (F v))
  rw [map_sum,map_sum]

theorem HalfPrice.mass (hp : HalfPrice h l j d c C Z) :
    ∀ᶠ i in l, (tilt (Z i) Set.univ).toReal ≤ Real.sqrt C := by
  have hzero : HasCompactSupport ⇑(0 : RealTest) := by
    change IsCompact (tsupport (0 : Point 2 → ℝ))
    simp
  have ha := hp (0,true) 0 0 hzero (by simp) 0
  simpa [energy,measureReal_def] using ha

set_option maxHeartbeats 800000 in
theorem HalfPrice.bounded (hp : HalfPrice h l j d c C Z)
    (hZ : ∀ i, IsBoundedObservable (Z i)) (hC : 0 ≤ C)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hf : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ Chart.exterior d) :
    Bounded (atTop.curry l) (fun t : ℕ × ι => tilt (Z t.2))
      (fun t σ => sample h c (j t.2) σ (componentTest (N := 2) q f)) := by
  obtain ⟨F,hF,hg⟩ := partition hf hs
  have hcur := tendsto_snd.mono_left (curry_le_prod :
    (atTop : Filter ℕ).curry l ≤ atTop ×ˢ l)
  have hMass := hcur.eventually hp.mass
  have hv (v : Face) : Bounded (atTop.curry l) (fun t : ℕ × ι => tilt (Z t.2))
      (fun t σ => sample h c (j t.2) σ (componentTest (N := 2) q (F v))) := by
    apply bounded_tilt (fun t => hZ t.2) (fun (t : ℕ × ι) =>
      .of_continuous ((continuous_eval_const (componentTest (N := 2) q (F v))).comp
        (sample_continuous (h := h) (c := c) hS (j t.2)))) hC
    · exact fun n => hcur.eventually (hp v q (F v) (hg v).1 (hg v).2 n)
    · intro n
      have ht := (power_limit (h := h) (c := c) hν hS hj (componentTest (N := 2) q (F v)) n).comp hcur
      exact ⟨_,ht.eventually (eventually_le_nhds (lt_add_one _))⟩
  convert bounded_sum (fun (t : ℕ × ι) => tilt_finite (hZ t.2)) ⟨_,hMass⟩ hv using 1
  funext t σ
  rw [Finset.sum_apply, hF,eval_sum]

set_option maxHeartbeats 800000 in
theorem HalfPrice.vanishes (hp : HalfPrice h l j d c C Z)
    (hZ : ∀ i, IsBoundedObservable (Z i))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hk : RepresentsCompactMoments (rescale Q c) K) (hL : 0 < L) (hw : 0 < w)
    (hf : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ Chart.exterior d) :
    Vanishes (atTop.curry l) (fun t : ℕ × ι => tilt (Z t.2))
      (fun t σ => sample h c (j t.2) σ (componentTest (N := 2) q (f - cut L w a b e t.1 f hf))) := by
  obtain ⟨F,hF,hg⟩ := partition hf hs
  let err (v : Face) (n : ℕ) := F v - cut L w a b e n (F v) (hg v).1
  have hErr (v n) : HasCompactSupport ⇑(err v n) := (hg v).1.sub (cut_compact ..)
  have hSupp (v n) : tsupport ⇑(err v n) ⊆ half d v := by
    refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport (⇑(F v)))).trans (hg v).2
    by_contra he
    apply hx
    change (F v - cut L w a b e n (F v) (hg v).1) x = 0
    rw [cut_error, image_eq_zero_of_notMem_tsupport he, zero_mul]
  have hv (v : Face) : Vanishes (atTop.curry l) (fun t : ℕ × ι => tilt (Z t.2))
      (fun t σ => sample h c (j t.2) σ (componentTest (N := 2) q (err v t.1))) := by
    apply vanishes_tilt (fun t => hZ t.2) (fun (t : ℕ × ι) =>
      .of_continuous ((continuous_eval_const (componentTest (N := 2) q (err v t.1))).comp
        (sample_continuous (h := h) (c := c) hS (j t.2))))
    · exact fun n => eventually_curry_iff.mpr (.of_forall fun m =>
        hp v q (err v m) (hErr v m) (hSupp v m) n)
    · intro n hn
      exact tendsto_curry_of_iterated
        (fun m => power_limit hν hS hj (componentTest (N := 2) q (err v m)) n)
        (moment_zero hk (show 0 < 2*n by omega) hL hw a b e q (hg v).1)
  convert finite_sum (fun (t : ℕ × ι) => tilt_finite (hZ t.2)) hv using 1
  funext t σ
  rw [Finset.sum_apply,cut_sub_sum hf (fun v => (hg v).1) hF,eval_sum]

private theorem word_smul (A : Block) (c : ℝ) (ω : Field 2) :
    word A (c • ω) = c^A.n * word A ω := by
  simp only [Bridge.Outward.word,smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Fin.prod_const]

private theorem sample_mixed (hZ : ∀ i, IsBoundedObservable (Z i))
    (hpos : ∀ i σ, 0 ≤ Z i σ) (A : Block) (i : ι) :
    (∫ σ, word A (sample h c (j i) σ) ∂tilt (Z i)) = c^A.n * mixed h j Z A i := by
  rw [tilted (hZ i).1 (hpos i),mixed, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change Z i σ * word A (c • Separation.Window.normalized h (j i) σ) =
    c^A.n * (Z i σ * word A (Separation.Window.normalized h (j i) σ))
  rw [word_smul]
  ring

set_option maxHeartbeats 800000 in
theorem HalfPrice.mixed_error (hp : HalfPrice h l j d c C Z)
    (hZ : ∀ i, IsBoundedObservable (Z i)) (hpos : ∀ i σ, 0 ≤ Z i σ)
    (hc : 0 < c) (hC : 0 ≤ C) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop) (hk : RepresentsCompactMoments (rescale Q c) K)
    (hw : 0 < w) {A : Block} (hA : Within (Chart.exterior d) A) :
    Tendsto (fun t : ℕ × ι => mixed h j Z A t.2 -
      mixed h j Z (filtered e a w t.1 hA) t.2) (atTop.curry l) (𝓝 0) := by
  have hm (t : ℕ × ι) := tilt_finite (hZ t.2)
  have hmb : ∃ C' : ℝ, ∀ᶠ t : ℕ × ι in atTop.curry l, (tilt (Z t.2) Set.univ).toReal ≤ C' :=
    ⟨_,eventually_curry_iff.mpr (.of_forall fun _ => hp.mass)⟩
  have hE : Vanishes (atTop.curry l) (fun t : ℕ × ι => tilt (Z t.2))
      (fun t σ => word A (sample h c (j t.2) σ) -
        word (filtered e a w t.1 hA) (sample h c (j t.2) σ)) := by
    convert Vanishes.finset_prod_sub hm hmb Finset.univ
      (F := fun i t σ => sample h c (j t.2) σ (A.tests i))
      (G := fun i t σ => sample h c (j t.2) σ ((filtered e a w t.1 hA).tests i))
      ?_ ?_ using 1
    · funext t σ
      simp only [Bridge.Outward.word,Finset.prod_apply,Pi.sub_apply]
      rfl
    · exact fun i _ => hp.bounded hZ hC hν hS hj (hA i).1 (hA i).2
    · intro i _
      have ht := hp.vanishes (q := A.l i) (e := e) (a := a) (b := phase i) hZ hν hS hj hk
        (period_pos A.n) hw (hA i).1 (hA i).2
      have he : (fun t : ℕ × ι => (fun σ => sample h c (j t.2) σ (A.tests i)) -
          (fun σ => sample h c (j t.2) σ ((filtered e a w t.1 hA).tests i))) =
          fun t σ => sample h c (j t.2) σ (componentTest (A.l i)
            (A.f i - cut (period A.n) w a (phase i) e t.1 (A.f i) (hA i).1)) :=
        funext fun t => funext fun σ =>
          slot_error (e := e) (a := a) (w := w) hA t.1 i (sample h c (j t.2) σ)
      rw [he]
      exact ht
  have ht := (hE.integral hm hmb).const_mul (c^A.n)⁻¹
  simp only [mul_zero] at ht
  refine ht.congr fun t => ?_
  let _ := hm t
  have hInt (B : Block) : Integrable (fun σ => word B (sample h c (j t.2) σ)) (tilt (Z t.2)) :=
    (continuous_finsetProd _ fun i _ =>
      (continuous_eval_const _).comp (sample_continuous hS (j t.2))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_sub (hInt _) (hInt _),sample_mixed hZ hpos,sample_mixed hZ hpos]
  change (c^A.n)⁻¹ * (c^A.n * mixed h j Z A t.2 - c^A.n *
    mixed h j Z (filtered e a w t.1 hA) t.2) = _
  rw [← mul_sub, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
