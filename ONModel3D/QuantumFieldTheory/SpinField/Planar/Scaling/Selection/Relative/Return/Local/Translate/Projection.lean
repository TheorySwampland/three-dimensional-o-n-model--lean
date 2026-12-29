module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Fill.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Bayes

/-! Pairing with finite exterior words identifies the actual conditional
expectation on the whole complement of a finite set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference MeasureTheory Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open scoped Classical ENNReal RealInnerProductSpace Topology

variable {A : Type} [MeasurableSpace A]

private abbrev windowInfo (A : Type) [MeasurableSpace A] (T : Finset Site) :
    MeasurableSpace (Site → A) :=
  MeasurableSpace.comap (T.restrict (π := fun _ => A)) inferInstance

private theorem window_le {S T : Finset Site} (h : S ⊆ T) : windowInfo A S ≤ windowInfo A T := by
  have hm : Measurable[windowInfo A T] (T.restrict (π := fun _ => A)) := comap_measurable _
  have hS : Measurable[windowInfo A T] (S.restrict (π := fun _ => A)) := by
    let _ : MeasurableSpace (Site → A) := windowInfo A T
    refine Measurable.of_eval fun i => ?_
    exact (measurable_pi_apply (⟨i.val,h i.property⟩ : ↥T)).comp hm
  exact hS.comap_le

private theorem window_exterior {B T : Finset Site} (h : Disjoint T B) :
    windowInfo A T ≤ Reference.exterior A B := by
  let E := (↑B : Set Site)ᶜ
  have hm : Measurable[Reference.exterior A B] (E.domRestrict (π := fun _ => A)) :=
    comap_measurable _
  have hS : Measurable[Reference.exterior A B] (T.restrict (π := fun _ => A)) := by
    let _ : MeasurableSpace (Site → A) := Reference.exterior A B
    refine Measurable.of_eval fun i => ?_
    exact (measurable_pi_apply (⟨i.val,fun hi => Finset.disjoint_left.mp h i.property hi⟩ : E)).comp hm
  exact hS.comap_le

private theorem exterior_generated (B : Finset Site) :
    (⨆ k : ℕ, windowInfo A (box k \ B)) = Reference.exterior A B := by
  refine le_antisymm (iSup_le fun k => window_exterior sdiff_disjoint) ?_
  let E := (↑B : Set Site)ᶜ
  have hE : Measurable[⨆ k : ℕ, windowInfo A (box k \ B)] (E.domRestrict (π := fun _ => A)) := by
    let _ : MeasurableSpace (Site → A) := ⨆ k : ℕ, windowInfo A (box k \ B)
    refine Measurable.of_eval fun i => ?_
    let k := ⌈‖i.val‖⌉₊
    have hi : i.val ∈ box k \ B :=
      Finset.mem_sdiff.mpr ⟨mem_box_norm.mpr (Nat.le_ceil _),i.property⟩
    have hm : Measurable[windowInfo A (box k \ B)]
        ((box k \ B).restrict (π := fun _ => A)) := comap_measurable _
    exact ((measurable_pi_apply (⟨i.val,hi⟩ : ↥(box k \ B))).comp hm).mono
      (le_iSup (fun k : ℕ => windowInfo A (box k \ B)) k) le_rfl
  exact hE.comap_le

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {b : ℕ} {K : Channel b A} (hk : K.push q = q)

theorem exterior_limit (B : Finset Site) (f : Hilbert q) :
    Tendsto (fun k : ℕ => (source hk).localize (box k \ B) f) atTop
      (𝓝 (condExpL2 ℝ ℝ (exterior_finset_le (A := A) B) f : Hilbert q)) := by
  let u := fun k : ℕ => windowInfo A (box k \ B)
  let hu (k : ℕ) : u k ≤ Reference.exterior A B := window_exterior sdiff_disjoint
  let hl (k : ℕ) := (hu k).trans (exterior_finset_le B)
  let Y : Hilbert q := condExpL2 ℝ ℝ (exterior_finset_le B) f
  let y (k : ℕ) : Hilbert q := condExpL2 ℝ ℝ (hl k) f
  have hy (k : ℕ) : y k = (source hk).localize (box k \ B) f := by
    have hA := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℝ) (hl k)
    rw [Lp.toLp_coeFn] at hA
    exact Lp.ext (hA.trans (Terminal.localize_ae hk (box k \ B) f).symm)
  have hmono : Monotone u := by
    intro i j hij
    apply window_le
    intro x hx
    obtain ⟨hi,hd⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr
      ⟨mem_box_norm.mpr ((mem_box_norm.mp hi).trans (by exact_mod_cast hij)),hd⟩
  have hgen : ∀ H : (Site → A) → ℝ, Measurable[Reference.exterior A B] H →
      ∃ G, Measurable[⨆ k, u k] G ∧ H =ᵐ[q.toMeasure] G := by
    intro H hH
    refine ⟨H,?_,Filter.EventuallyEq.rfl⟩
    rwa [exterior_generated (A := A) B]
  have hlim := Recovery.Separation.Fill.Limit.converges q.toMeasure hmono
    (exterior_finset_le B) hu hgen (Lp.memLp f)
  have hsquare (k : ℕ) : ‖y k - Y‖ ^ 2 =
      ∫ σ, ((q.toMeasure[f | Reference.exterior A B]) σ - (q.toMeasure[f | u k]) σ)^2
        ∂q.toMeasure := by
    have hY := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℝ) (exterior_finset_le B)
    have hy₀ := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℝ) (hl k)
    rw [Lp.toLp_coeFn] at hY hy₀
    rw [norm_sub_rev,← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub Y (y k),hY,hy₀] with σ h₁ h₂ h₃
    change Y σ = _ at h₂
    change y k σ = _ at h₃
    rw [Real.inner_apply,h₁,Pi.sub_apply,h₂,h₃,pow_two]
  have hdist : Tendsto (fun k => ‖y k - Y‖) atTop (𝓝 0) := by
    have hs := hlim.congr fun k => (hsquare k).symm
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt
  exact (tendsto_iff_norm_sub_tendsto_zero.mpr hdist).congr hy

include hk in
theorem exterior_ext (B : Finset Site) {f g : Hilbert q}
    (h : ∀ T : Finset Site, Disjoint T B → ∀ a : ↥T → A,
      ⟪(Hilbert.tests q).word T a,f⟫ = ⟪(Hilbert.tests q).word T a,g⟫) :
    (condExpL2 ℝ ℝ (exterior_finset_le (A := A) B) f : Hilbert q) =
      (condExpL2 ℝ ℝ (exterior_finset_le (A := A) B) g : Hilbert q) := by
  refine tendsto_nhds_unique (exterior_limit hk B f) ((exterior_limit hk B g).congr fun k => ?_)
  rw [Sample.localize_apply,Sample.localize_apply,Sample.projection,Sample.projection]
  apply congrArg
  funext a
  apply mul_left_cancel₀ ((source hk).positive _ a).ne'
  rw [← LocalTest.inner_average hk,← LocalTest.inner_average hk]
  exact (h _ sdiff_disjoint a).symm

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem exterior_fixed (B : Finset Site) {f : Hilbert q}
    (h : AEStronglyMeasurable[Reference.exterior A B] (⇑f) q.toMeasure) :
    (condExpL2 ℝ ℝ (exterior_finset_le (A := A) B) f : Hilbert q) = f := by
  apply Lp.ext
  have ha := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℝ) (exterior_finset_le B)
  rw [Lp.toLp_coeFn] at ha
  exact ha.trans (condExp_of_aestronglyMeasurable' (exterior_finset_le B) h ((Lp.memLp f).integrable (by norm_num)))

include hk in
theorem single_exterior (i : Site) (f : Hilbert q) :
    LocalTest.condition q i f =
      (condExpL2 ℝ ℝ (exterior_finset_le (A := A) {i}) f : Hilbert q) := by
  let Y : Hilbert q := condExpL2 ℝ ℝ (exterior_finset_le (A := A) {i}) f
  have hy : LocalTest.condition q i f = LocalTest.condition q i Y := by
    refine LocalTest.condition_eq fun T hi a => ?_
    have hT : Disjoint T ({i} : Finset Site) := Finset.disjoint_singleton_right.mpr hi
    have hm : AEStronglyMeasurable[Reference.exterior A {i}]
        (⇑((Hilbert.tests q).word T a)) q.toMeasure := by
      have hw : ⇑((Hilbert.tests q).word T a) =ᵐ[q.toMeasure]
          (event T a).indicator (fun _ => (1:ℝ)) :=
        indicatorConstLp_coeFn (hs := measurable_event T a) (hμs := measure_ne_top _ _)
      let _ : MeasurableSpace (Site → A) := Reference.exterior A {i}
      have hmeas : Measurable (T.restrict (π := fun _ => A)) :=
        (comap_measurable (T.restrict (π := fun _ => A))).mono (window_exterior hT) le_rfl
      exact ((measurable_const.indicator ((measurableSet_singleton a).preimage hmeas)).aestronglyMeasurable.congr
        hw.symm)
    exact (real_inner_comm _ _).trans
      ((inner_condExpL2_eq_inner_fun (𝕜 := ℝ) (exterior_finset_le {i}) f _ hm).symm.trans
        (real_inner_comm _ _))
  have hfix (k : ℕ) : LocalTest.condition q i ((source hk).localize (box k \ {i}) f) =
      (source hk).localize (box k \ {i}) f := by
    rw [Sample.localize_apply,Sample.projection]
    exact LocalTest.condition_expand (fun h => (mem_sdiff.mp h).2 (mem_singleton_self _)) _
  have hlim := exterior_limit hk {i} f
  have hcont := ((LocalTest.condition q i).continuous.tendsto Y).comp hlim
  exact hy.trans (tendsto_nhds_unique (hcont.congr hfix) hlim)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
