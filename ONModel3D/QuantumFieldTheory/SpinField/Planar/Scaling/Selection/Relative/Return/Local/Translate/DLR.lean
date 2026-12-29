module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Neighbor

/-! A coefficient reading that obeys every single-site equation
is invariant under the true conditional average outside any finite box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Reference MeasureTheory Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open LocalTest (regular flag eliminate times times_ae cut_ae multiply)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

def wordProbability (e : Estimates hk) (B : Finset Site) (x : ↥B → A) : regular hk :=
  (regular_word_probability e B x).choose

theorem wordProbability_ae (e : Estimates hk) (B : Finset Site) (x : ↥B → A) :
    ⇑(wordProbability e B x).val =ᵐ[q.toMeasure]
      q.toMeasure[(boxWord e B x).val | Reference.exterior A B] :=
  (regular_word_probability e B x).choose_spec

private theorem wordProbability_measurable (e : Estimates hk) (B : Finset Site) (x : ↥B → A) :
    AEStronglyMeasurable[Reference.exterior A B] (⇑(wordProbability e B x).val) q.toMeasure :=
  stronglyMeasurable_condExp.aestronglyMeasurable.congr (wordProbability_ae e B x).symm

private def project (B : Finset Site) : Hilbert q →ₗ[ℝ] Hilbert q :=
  (lpMeas ℝ ℝ (Reference.exterior A B) 2 q.toMeasure).subtype.comp
    (condExpL2 ℝ ℝ (exterior_finset_le (A := A) B)).toLinearMap

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
private theorem project_ae (B : Finset Site) (f : Hilbert q) :
    ⇑(project B f) =ᵐ[q.toMeasure] q.toMeasure[f | Reference.exterior A B] :=
  exteriorProject_ae B f

private theorem sum_wordProbability (e : Estimates hk) (B : Finset Site) :
    (∑ x : ↥B → A, wordProbability e B x) = oneTest e := by
  have h (x : ↥B → A) : (wordProbability e B x).val = project B (boxWord e B x).val :=
    Lp.ext ((wordProbability_ae e B x).trans (project_ae B _).symm)
  have hflags : (∑ x : ↥B → A, boxWord e B x) = oneTest e :=
    (LocalTest.label (hk := hk)).total B (oneTest e)
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp_rw [h]
  rw [← map_sum,← Submodule.coe_sum,hflags]
  apply exterior_fixed B
  exact (aestronglyMeasurable_const (b := (1:ℝ))).congr (oneTest_ae e).symm

private theorem probability_inverse (e : Estimates hk) (B : Finset Site) (x : ↥B → A) :
    ⇑(wordProbability e B x).val * ⇑(inverseWord e B x).val =ᵐ[q.toMeasure] (fun _ => (1:ℝ)) := by
  let w := boxWord e B x
  let r := inverseWord e B x
  have hr : AEStronglyMeasurable[Reference.exterior A B] (⇑r.val) q.toMeasure :=
    fillWord_exterior e B x _
  have hprod : Integrable (⇑w.val * ⇑r.val) q.toMeasure :=
    ((Lp.memLp (times w r).val).integrable (by norm_num)).congr (times_ae w r)
  refine ((wordProbability_ae e B x).mul (Filter.EventuallyEq.rfl : ⇑r.val =ᵐ[q.toMeasure] ⇑r.val)).trans ?_
  refine (condExp_mul_of_aestronglyMeasurable_right hr hprod
    ((Lp.memLp w.val).integrable (by norm_num))).symm.trans ?_
  refine (condExp_congr_ae (times_ae w r).symm).trans ?_
  rw [← flag_eq_times_word]
  exact exterior_inverseWord e B x

private theorem flag_normalized (e : Estimates hk) (B : Finset Site) (x : ↥B → A)
    (g : regular hk) :
    flag B x (times (inverseWord e B x) (times (wordProbability e B x) g)) = flag B x g := by
  apply Subtype.ext
  apply Lp.ext
  let p := wordProbability e B x
  let r := inverseWord e B x
  change ⇑(LocalTest.cut B x (times r (times p g)).val) =ᵐ[q.toMeasure]
    ⇑(LocalTest.cut B x g.val)
  filter_upwards [cut_ae B x (times r (times p g)).val,cut_ae B x g.val,
    times_ae r (times p g),times_ae p g,probability_inverse e B x] with σ ha hb hc hd he
  rw [ha,hb,hc,Pi.mul_apply,hd,Pi.mul_apply]
  split
  · change p.val σ * r.val σ = 1 at he
    calc
      _ = (p.val σ * r.val σ) * g.val σ := by ring
      _ = _ := by rw [he,one_mul]
  · rfl

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem normalized_reading (e : Estimates hk) (w : regular hk →ₗ[ℝ] E)
    (hw : ∀ i f, w (eliminate e i f) = w f) {B : Finset Site} (x y : ↥B → A)
    (g : regular hk)
    (hg : AEStronglyMeasurable[Reference.exterior A B] (⇑g.val) q.toMeasure) :
    w (flag B x (times (inverseWord e B x) g)) =
      w (flag B y (times (inverseWord e B y) g)) := by
  suffices h : ∀ (T : Finset Site) (x y : ↥B → A),
      (∀ j : ↥B, j.val ∉ T → x j = y j) →
      w (flag B x (times (inverseWord e B x) g)) =
        w (flag B y (times (inverseWord e B y) g)) from
    h B x y (fun j hj => (hj j.property).elim)
  intro T x y hxy
  induction T using Finset.induction_on generalizing x y with
  | empty =>
    have he : x = y := funext (fun j => hxy j (notMem_empty _))
    rw [he]
  | @insert i T hi ih =>
    let z : ↥B → A := fun j => if j.val = i then y j else x j
    have hx : ∀ j : ↥B, j.val ≠ i → x j = z j :=
      fun j hj => (ite_eq_right hj).symm
    have hy : ∀ j : ↥B, j.val ∉ T → z j = y j := by
      intro j hj
      by_cases he : j.val = i
      · exact ite_eq_left he
      · exact (ite_eq_right he).trans (hxy j (fun k => (mem_insert.mp k).elim he hj))
    calc
      _ = w (eliminate e i (flag B x (times (inverseWord e B x) g))) := (hw _ _).symm
      _ = w (eliminate e i (flag B z (times (inverseWord e B z) g))) :=
        congrArg w (normalizedWord_neighbor e hx g hg)
      _ = w (flag B z (times (inverseWord e B z) g)) := hw _ _
      _ = _ := ih z y hy

private theorem reading_flag (e : Estimates hk) (w : regular hk →ₗ[ℝ] E)
    (hw : ∀ i f, w (eliminate e i f) = w f) {B : Finset Site} (x : ↥B → A)
    (g : regular hk)
    (hg : AEStronglyMeasurable[Reference.exterior A B] (⇑g.val) q.toMeasure) :
    w (flag B x g) = w (times (wordProbability e B x) g) := by
  let L := w.comp ((flag B x).comp (multiply (inverseWord e B x)))
  have h (y : ↥B → A) : w (flag B y g) = L (times (wordProbability e B y) g) := by
    let t := times (wordProbability e B y) g
    have hm : AEStronglyMeasurable[Reference.exterior A B] (⇑t.val) q.toMeasure :=
      ((wordProbability_measurable e B y).mul hg).congr (times_ae _ _).symm
    change w (flag B y g) = w (flag B x (times (inverseWord e B x) t))
    rw [← flag_normalized e B y g]
    exact normalized_reading e w hw y x t hm
  have hL (u : regular hk)
      (hu : AEStronglyMeasurable[Reference.exterior A B] (⇑u.val) q.toMeasure) :
      w u = L u := by
    have he (y : ↥B → A) : w (flag B y u) = L (times (wordProbability e B y) u) := by
      let t := times (wordProbability e B y) u
      have hm : AEStronglyMeasurable[Reference.exterior A B] (⇑t.val) q.toMeasure :=
        ((wordProbability_measurable e B y).mul hu).congr (times_ae _ _).symm
      change w (flag B y u) = w (flag B x (times (inverseWord e B x) t))
      rw [← flag_normalized e B y u]
      exact normalized_reading e w hw y x t hm
    have hs : (∑ y : ↥B → A, flag B y u) = u := (LocalTest.label (hk := hk)).total B u
    have hp : (∑ y : ↥B → A, times (wordProbability e B y) u) = u := by
      calc
        _ = ∑ y : ↥B → A, multiply u (wordProbability e B y) :=
          sum_congr rfl fun y _ => LocalTest.times_comm _ _
        _ = u := by
          rw [← map_sum,sum_wordProbability]
          exact LocalTest.times_unit e u
    calc
      w u = ∑ y : ↥B → A, w (flag B y u) := by rw [← map_sum,hs]
      _ = ∑ y : ↥B → A, L (times (wordProbability e B y) u) :=
        sum_congr rfl fun y _ => he y
      _ = L u := by rw [← map_sum,hp]
  have hm : AEStronglyMeasurable[Reference.exterior A B]
      (⇑(times (wordProbability e B x) g).val) q.toMeasure :=
    ((wordProbability_measurable e B x).mul hg).congr (times_ae _ _).symm
  exact (h x).trans (hL _ hm).symm

def exteriorRegular (e : Estimates hk) (B : Finset Site) (f : regular hk) : regular hk :=
  ∑ x : ↥B → A, times (wordProbability e B x) (fillWord e B x f)

private theorem project_branch (e : Estimates hk) (B : Finset Site) (x : ↥B → A)
    (f : regular hk) :
    project B (flag B x f).val = (times (wordProbability e B x) (fillWord e B x f)).val := by
  let g := fillWord e B x f
  let w := boxWord e B x
  have hg : AEStronglyMeasurable[Reference.exterior A B] (⇑g.val) q.toMeasure :=
    fillWord_exterior e B x f
  have hi (v : regular hk) : Integrable (⇑v.val) q.toMeasure :=
    (Lp.memLp v.val).integrable (by norm_num)
  have ht : Integrable (⇑w.val * ⇑g.val) q.toMeasure :=
    (hi (times w g)).congr (times_ae _ _)
  rw [← fillWord_mark e B x f,flag_eq_times_word]
  apply Lp.ext
  refine (project_ae B _).trans ((condExp_congr_ae (times_ae w g)).trans ?_)
  refine (condExp_mul_of_aestronglyMeasurable_right hg ht (hi w)).trans ?_
  exact (((wordProbability_ae e B x).symm.mul
    (Filter.EventuallyEq.rfl : ⇑g.val =ᵐ[q.toMeasure] ⇑g.val))).trans (times_ae _ _).symm

theorem exteriorRegular_ae (e : Estimates hk) (B : Finset Site) (f : regular hk) :
    ⇑(exteriorRegular e B f).val =ᵐ[q.toMeasure] q.toMeasure[f.val | Reference.exterior A B] := by
  have hs : (∑ x : ↥B → A, flag B x f) = f := (LocalTest.label (hk := hk)).total B f
  have hv : (exteriorRegular e B f).val = project B f.val := by
    simp only [exteriorRegular,Submodule.coe_sum,← project_branch e B]
    rw [← map_sum,← Submodule.coe_sum,hs]
  rw [hv]
  exact project_ae B f.val

theorem reading_exterior (e : Estimates hk) (w : regular hk →ₗ[ℝ] E)
    (hw : ∀ i f, w (eliminate e i f) = w f) (B : Finset Site) (f : regular hk) :
    w (exteriorRegular e B f) = w f := by
  have hs : (∑ x : ↥B → A, flag B x f) = f := (LocalTest.label (hk := hk)).total B f
  rw [exteriorRegular,map_sum]
  calc
    _ = ∑ x : ↥B → A, w (flag B x f) := by
      refine sum_congr rfl fun x _ => ?_
      rw [← reading_flag e w hw x _ (fillWord_exterior e B x f),fillWord_mark]
    _ = _ := by rw [← map_sum,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
