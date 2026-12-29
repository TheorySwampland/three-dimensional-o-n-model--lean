module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Kernel

/-! An exterior regular multiplier has the same projected value on
normalized words that differ at only one specified site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Reference MeasureTheory Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open LocalTest (regular flag eliminate times times_ae cut cut_ae cut_one cut_inner cut_commute)
open scoped Classical ENNReal RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

def outsidePart {B T : Finset Site} (y : ↥T → A) (j : ↥(T \ B)) : A :=
  y ⟨j.val,(Finset.mem_sdiff.mp j.property).1⟩

omit [Fintype A] [Nonempty A] in
private theorem cut_overlap {B T : Finset Site} (x : ↥B → A) (y : ↥T → A) (f : Hilbert q) :
    cut T y (cut B x f) =
      if ∀ (j : ↥B) (hj : j.val ∈ T), x j = y ⟨j.val,hj⟩ then
        cut (T \ B) (outsidePart y) (cut B x f)
      else 0 := by
  apply Lp.ext
  filter_upwards [cut_ae T y (cut B x f),cut_ae B x f,
    cut_ae (T \ B) (outsidePart y) (cut B x f),
    Lp.coeFn_zero (μ := q.toMeasure) (p := 2) (E := ℝ)] with σ hT hB hD hzero
  rw [hT,hB]
  by_cases hσ : B.restrict (π := fun _ => A) σ = x
  · have hword : T.restrict (π := fun _ => A) σ = y ↔
        (∀ (j : ↥B) (hj : j.val ∈ T), x j = y ⟨j.val,hj⟩) ∧
          (T \ B).restrict (π := fun _ => A) σ = outsidePart y := by
      constructor
      · intro he
        exact ⟨fun j hj => (congrFun hσ j).symm.trans (congrFun he ⟨j.val,hj⟩),
          funext fun j => congrFun he ⟨j.val,(mem_sdiff.mp j.property).1⟩⟩
      · rintro ⟨hc,hout⟩
        funext j
        by_cases hj : j.val ∈ B
        · exact (congrFun hσ ⟨j.val,hj⟩).trans (hc ⟨j.val,hj⟩ j.property)
        · exact congrFun hout ⟨j.val,mem_sdiff.mpr ⟨j.property,hj⟩⟩
    rw [ite_eq_left hσ]
    by_cases hc : ∀ (j : ↥B) (hj : j.val ∈ T), x j = y ⟨j.val,hj⟩
    · rw [ite_eq_left hc,hD,hB,ite_eq_left hσ]
      by_cases hd : (T \ B).restrict (π := fun _ => A) σ = outsidePart y
      · rw [ite_eq_left (hword.mpr ⟨hc,hd⟩),ite_eq_left hd]
      · rw [ite_eq_right (fun he => hd (hword.mp he).2),ite_eq_right hd]
    · have hn : T.restrict (π := fun _ => A) σ ≠ y := fun he => hc (hword.mp he).1
      rw [ite_eq_right hc,ite_eq_right hn,hzero]
      rfl
  · rw [ite_eq_right hσ]
    by_cases hc : ∀ (j : ↥B) (hj : j.val ∈ T), x j = y ⟨j.val,hj⟩
    · rw [ite_eq_left hc,hD,hB,ite_eq_right hσ]
      simp
    · rw [ite_eq_right hc,hzero]
      simp

private theorem mask_times_local (B : Finset Site) (x : ↥B → A)
    (f g : regular hk) :
    flag B x (times f g) = times (flag B x f) g := by
  apply Subtype.ext
  apply Lp.ext
  change ⇑(cut B x (times f g).val) =ᵐ[q.toMeasure] ⇑(times (flag B x f) g).val
  filter_upwards [cut_ae B x (times f g).val,cut_ae B x f.val,
    times_ae f g,times_ae (flag B x f) g] with σ h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.mul_apply]
  change _ = cut B x f.val σ * g.val σ
  rw [h₂,h₃,Pi.mul_apply]
  split <;> simp

theorem normalizedWord_expectation (e : Estimates hk) {B : Finset Site} (x : ↥B → A)
    (g : regular hk)
    (hg : AEStronglyMeasurable[Reference.exterior A B] (⇑g.val) q.toMeasure) :
    q.toMeasure[(flag B x (times (inverseWord e B x) g)).val | Reference.exterior A B]
      =ᵐ[q.toMeasure] ⇑g.val := by
  rw [mask_times_local]
  let f := flag B x (inverseWord e B x)
  have htimes := times_ae f g
  have hf : Integrable (⇑f.val) q.toMeasure := (Lp.memLp f.val).integrable (by norm_num)
  have hint : Integrable (⇑f.val * ⇑g.val) q.toMeasure :=
    ((Lp.memLp (times f g).val).integrable (by norm_num)).congr htimes
  refine (condExp_congr_ae htimes).trans ?_
  refine (condExp_mul_of_aestronglyMeasurable_right hg hint hf).trans ?_
  filter_upwards [exterior_inverseWord e B x] with σ hσ
  simp only [Pi.mul_apply]
  exact (congrArg (· * g.val σ) hσ).trans (one_mul _)

theorem normalizedWord_neighbor (e : Estimates hk) {B : Finset Site} {i : Site}
    {x y : ↥B → A} (hxy : ∀ j : ↥B, j.val ≠ i → x j = y j)
    (g : regular hk)
    (hg : AEStronglyMeasurable[Reference.exterior A B] (⇑g.val) q.toMeasure) :
    eliminate e i (flag B x (times (inverseWord e B x) g)) =
      eliminate e i (flag B y (times (inverseWord e B y) g)) := by
  apply Subtype.ext
  change LocalTest.condition q i _ = LocalTest.condition q i _
  refine LocalTest.condition_eq fun T hi a => ?_
  let U := T \ B
  let t := outsidePart (B := B) a
  let X := (flag B x (times (inverseWord e B x) g)).val
  let Y := (flag B y (times (inverseWord e B y) g)).val
  have hU : Disjoint U B := sdiff_disjoint
  have hmeas : AEStronglyMeasurable[Reference.exterior A B] (⇑((Hilbert.tests q).word U t))
      q.toMeasure := by
    let f : (↥U → A) → ℝ := fun z => if z = t then 1 else 0
    have he : (Hilbert.tests q).expand U f = (Hilbert.tests q).word U t := by
      simp [Tests.expand,f]
    rw [← he]
    exact table_exterior hU f
  have hX : (condExpL2 ℝ ℝ (exterior_finset_le (A := A) B) X : Hilbert q) = g.val :=
    Lp.ext ((exteriorProject_ae B X).trans (normalizedWord_expectation e x g hg))
  have hY : (condExpL2 ℝ ℝ (exterior_finset_le (A := A) B) Y : Hilbert q) = g.val :=
    Lp.ext ((exteriorProject_ae B Y).trans (normalizedWord_expectation e y g hg))
  have hpair : ⟪(Hilbert.tests q).word U t,X⟫ = ⟪(Hilbert.tests q).word U t,Y⟫ := by
    have h₁ := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) (exterior_finset_le B) X _ hmeas
    have h₂ := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) (exterior_finset_le B) Y _ hmeas
    rw [hX] at h₁
    rw [hY] at h₂
    calc
      _ = ⟪X,(Hilbert.tests q).word U t⟫ := real_inner_comm _ _
      _ = ⟪Y,(Hilbert.tests q).word U t⟫ := h₁.symm.trans h₂
      _ = _ := real_inner_comm _ _
  have hxy' : (∀ (j : ↥B) (hj : j.val ∈ T), x j = a ⟨j.val,hj⟩) ↔
      ∀ (j : ↥B) (hj : j.val ∈ T), y j = a ⟨j.val,hj⟩ := by
    constructor <;> intro h j hj
    · rw [← hxy j (fun he => hi (he ▸ hj))]
      exact h j hj
    · rw [hxy j (fun he => hi (he ▸ hj))]
      exact h j hj
  change ⟪(Hilbert.tests q).word T a,X⟫ = ⟪(Hilbert.tests q).word T a,Y⟫
  rw [← cut_one T a,cut_inner,cut_inner]
  change ⟪(Hilbert.tests q).one, cut T a (cut B x _)⟫ =
    ⟪(Hilbert.tests q).one, cut T a (cut B y _)⟫
  rw [cut_overlap x a,cut_overlap y a]
  by_cases hx : ∀ (j : ↥B) (hj : j.val ∈ T), x j = a ⟨j.val,hj⟩
  · rw [ite_eq_left hx,ite_eq_left (hxy'.mp hx)]
    change ⟪(Hilbert.tests q).one,cut U t X⟫ = ⟪(Hilbert.tests q).one,cut U t Y⟫
    rw [← cut_inner _ _ (Hilbert.tests q).one X,
      ← cut_inner _ _ (Hilbert.tests q).one Y,cut_one]
    exact hpair
  · rw [ite_eq_right hx,ite_eq_right (fun hy => hx (hxy'.mpr hy))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
