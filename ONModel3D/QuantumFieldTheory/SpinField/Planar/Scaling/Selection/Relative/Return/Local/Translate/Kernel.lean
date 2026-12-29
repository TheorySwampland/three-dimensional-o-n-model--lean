module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Reciprocal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Core
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.Normed.Field.Basic

/-! Actual probabilities of finite words conditioned on the entire
exterior are regular tests. Their regular reciprocals are constructed
from the stationary channel and finite letter substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Reference MeasureTheory Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open LocalTest (regular flag reverse times times_ae cut_one cut_ae regular_one)
open scoped Classical ENNReal NNReal RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

def oneTest (e : Estimates hk) : regular hk := ⟨_,regular_one e⟩

theorem oneTest_ae (e : Estimates hk) : ⇑(oneTest e).val =ᵐ[q.toMeasure] (fun _ => (1:ℝ)) := by
  simpa only [Set.indicator_univ] using!
    @indicatorConstLp_coeFn _ _ _ 2 q.toMeasure _ _ MeasurableSet.univ
      (measure_ne_top _ _) (1:ℝ)

def boxWord (e : Estimates hk) (B : Finset Site) (x : ↥B → A) : regular hk :=
  flag B x (oneTest e)

theorem boxWord_ae (e : Estimates hk) (B : Finset Site) (x : ↥B → A) :
    ⇑(boxWord e B x).val =ᵐ[q.toMeasure] (event B x).indicator (fun _ => (1:ℝ)) := by
  have he : (boxWord e B x).val = (Hilbert.tests q).word B x := cut_one B x
  rw [he]
  exact indicatorConstLp_coeFn (hs := measurable_event B x) (hμs := measure_ne_top _ _)

def fillWord (e : Estimates hk) (B : Finset Site) (x : ↥B → A) : Module.End ℝ (regular hk) :=
  fill e (fun i => if h : i ∈ B then x ⟨i,h⟩ else Classical.choice ‹Nonempty A›) B.toList

theorem fillWord_mark (e : Estimates hk) (B : Finset Site) (x : ↥B → A) (f : regular hk) :
    flag B x (fillWord e B x f) = flag B x f := by
  unfold fillWord
  let a := fun i => if h : i ∈ B then x ⟨i,h⟩ else Classical.choice ‹Nonempty A›
  have hx : (fun i : ↥B => a i) = x := by
    funext i
    exact dite_eq_left i.property
  simpa only [hx] using fill_mark e a B.toList B
    (fun i hi => Finset.mem_toList.mp hi) f

theorem fillWord_exterior (e : Estimates hk) (B : Finset Site) (x : ↥B → A) (f : regular hk) :
    AEStronglyMeasurable[Reference.exterior A B] (⇑(fillWord e B x f).val) q.toMeasure := by
  have h := fill_exterior e
    (fun i => if h : i ∈ B then x ⟨i,h⟩ else Classical.choice ‹Nonempty A›) B.toList f
  exact h.mono (show Reference.exterior A B.toList.toFinset ≤ Reference.exterior A B from
    (congrArg (Reference.exterior A) (Finset.toList_toFinset B)).le)

def inverseWord (e : Estimates hk) (B : Finset Site) (x : ↥B → A) : regular hk :=
  fillWord e B x (reverse e (reciprocalTest e B x))

theorem inverseWord_pair (e : Estimates hk) {B U : Finset Site} (h : Disjoint B U)
    (x : ↥B → A) (y : ↥U → A) :
    ⟪(Hilbert.tests q).word U y,(flag B x (inverseWord e B x)).val⟫ =
      ⟪(Hilbert.tests q).word U y,(Hilbert.tests q).one⟫ := by
  unfold inverseWord
  rw [fillWord_mark]
  change ⟪(Hilbert.tests q).word U y,LocalTest.cut B x
    (step hk (reciprocalTest e B x).val)⟫ = _
  rw [reciprocalTest_val]
  exact reciprocal_pair hk h x y

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem exteriorProject_ae (B : Finset Site) (f : Hilbert q) :
    ⇑(condExpL2 ℝ ℝ (exterior_finset_le (A := A) B) f : Hilbert q) =ᵐ[q.toMeasure]
      q.toMeasure[f | Reference.exterior A B] := by
  have h := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℝ) (exterior_finset_le B)
  rwa [Lp.toLp_coeFn] at h

theorem exterior_inverseWord (e : Estimates hk) (B : Finset Site) (x : ↥B → A) :
    q.toMeasure[(flag B x (inverseWord e B x)).val | Reference.exterior A B]
      =ᵐ[q.toMeasure] (fun _ => (1:ℝ)) := by
  let F := (flag B x (inverseWord e B x)).val
  let U := (oneTest e).val
  have he := exterior_ext hk B (f := F) (g := U)
    (fun _ h a => inverseWord_pair e h.symm x a)
  have hm : AEStronglyMeasurable[Reference.exterior A B] (⇑U) q.toMeasure :=
    (aestronglyMeasurable_const (b := (1:ℝ))).congr (oneTest_ae e).symm
  rw [exterior_fixed B hm] at he
  exact (exteriorProject_ae B F).symm.trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun z : Hilbert q => ⇑z) he)).trans (oneTest_ae e))

theorem flag_eq_times_word (e : Estimates hk) (B : Finset Site) (x : ↥B → A) (f : regular hk) :
    flag B x f = times (boxWord e B x) f := by
  apply Subtype.ext
  apply Lp.ext
  change ⇑(LocalTest.cut B x f.val) =ᵐ[q.toMeasure] ⇑(times (boxWord e B x) f).val
  filter_upwards [cut_ae B x f.val,boxWord_ae e B x,times_ae (boxWord e B x) f]
    with σ hσ hword hmul
  rw [hmul,Pi.mul_apply,hword,hσ]
  simp [event,mem_cylinder,Set.indicator_apply]

private theorem clipInv_lipschitz : LipschitzWith 1 (fun r : ℝ => (max 1 r)⁻¹) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h₁ : 0 < max (1:ℝ) x := zero_lt_one.trans_le (le_max_left _ _)
  have h₂ : 0 < max (1:ℝ) y := zero_lt_one.trans_le (le_max_left _ _)
  have h := (LipschitzWith.id.const_max (1:ℝ)).dist_le_mul y x
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,id_eq,abs_sub_comm y x] at h ⊢
  rw [inv_sub_inv h₁.ne' h₂.ne',abs_div,
    abs_of_pos (mul_pos h₁ h₂)]
  exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
    (le_max_left _ _) (le_max_left _ _))).trans h

theorem regular_word_probability (e : Estimates hk) (B : Finset Site) (x : ↥B → A) :
    ∃ p : regular hk, ⇑p.val =ᵐ[q.toMeasure]
      q.toMeasure[(boxWord e B x).val | Reference.exterior A B] := by
  let r := inverseWord e B x
  let w := boxWord e B x
  let P := q.toMeasure[w.val | Reference.exterior A B]
  have hm : AEStronglyMeasurable[Reference.exterior A B] (⇑r.val) q.toMeasure :=
    fillWord_exterior e B x _
  have hi (f : regular hk) : Integrable (⇑f.val) q.toMeasure :=
    (Lp.memLp f.val).integrable (by norm_num)
  have htimes := times_ae w r
  have hprod : Integrable (⇑w.val * ⇑r.val) q.toMeasure := (hi _).congr htimes
  have hnormal : P * ⇑r.val =ᵐ[q.toMeasure] (fun _ => (1:ℝ)) := by
    refine (condExp_mul_of_aestronglyMeasurable_right hm hprod (hi w)).symm.trans ?_
    refine (condExp_congr_ae htimes.symm).trans ?_
    rw [← flag_eq_times_word]
    exact exterior_inverseWord e B x
  have hpos : ∀ᵐ σ ∂q.toMeasure, 0 < P σ := by
    obtain ⟨κ,hκ,hbound⟩ := K.positive
    have hlow := K.lower q hκ.le hbound
    rw [hk] at hlow
    have hh := hlow.conditional hκ.le B x ⟨Reference.exterior A B,Set.mem_Iic.mpr le_rfl⟩
    have he := condExp_congr_ae (m := Reference.exterior A B) (boxWord_ae e B x)
    filter_upwards [hh,he] with σ hσ hEq
    have hp : 0 < κ^B.card := pow_pos hκ _
    change P σ = _ at hEq
    rw [hEq]
    exact hp.trans_le hσ
  have hle : ∀ᵐ σ ∂q.toMeasure, P σ ≤ 1 := by
    have he : ⇑w.val ≤ᵐ[q.toMeasure] (fun _ => (1:ℝ)) := by
      filter_upwards [boxWord_ae e B x] with σ hσ
      rw [hσ]
      by_cases h : σ ∈ event B x <;> simp [h]
    have hu := condExp_mono (m := Reference.exterior A B) (hi w) (integrable_const (1:ℝ)) he
    rw [condExp_const (exterior_finset_le B) (1:ℝ)] at hu
    filter_upwards [hu] with σ hσ
    exact hσ
  obtain ⟨p,hp⟩ := regular_lipschitz r clipInv_lipschitz
    (M := 1) (fun u => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (le_max_left _ _)))]
      exact inv_le_one_of_one_le₀ (le_max_left _ _))
  refine ⟨p,?_⟩
  filter_upwards [hp,hnormal,hpos,hle] with σ hσ he hP h₁
  change P σ * r.val σ = 1 at he
  have hr : 1 ≤ r.val σ := by
    by_contra! hc
    have hn := mul_pos hP (sub_pos.mpr hc)
    nlinarith
  have hr' : r.val σ ≠ 0 := (zero_lt_one.trans_le hr).ne'
  rw [hσ,Function.comp_apply,max_eq_right hr]
  apply mul_right_cancel₀ hr'
  rw [inv_mul_cancel₀ hr',he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
