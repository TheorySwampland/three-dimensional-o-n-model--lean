module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Remote.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Fill.Limit

/-! The finite physical exterior estimates extend to the actual conditional
expectation on the entire exterior under the same letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit Filter Stress
open Letter.Packet.Field
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (Band)
open scoped Classical ENNReal RealInnerProductSpace Topology

variable {A : Type} [MeasurableSpace A]

theorem exterior_le (D : ℕ) : Reference.exterior A (box D) ≤
    inferInstanceAs (MeasurableSpace (Site → A)) :=
  (Set.measurable_restrict (↑(box D) : Set Site)ᶜ).comap_le

private def outerWindow (D k : ℕ) : Finset Site := box k \ box D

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

private theorem window_exterior (D k : ℕ) : windowInfo A (outerWindow D k) ≤
    Reference.exterior A (box D) := by
  let E := (↑(box D) : Set Site)ᶜ
  have hm : Measurable[Reference.exterior A (box D)] (E.domRestrict (π := fun _ => A)) :=
    comap_measurable _
  have hS : Measurable[Reference.exterior A (box D)] ((outerWindow D k).restrict
      (π := fun _ => A)) := by
    let _ : MeasurableSpace (Site → A) := Reference.exterior A (box D)
    refine Measurable.of_eval fun i => ?_
    exact (measurable_pi_apply (⟨i.val,(Finset.mem_sdiff.mp i.property).2⟩ : E)).comp hm
  exact hS.comap_le

private theorem exterior_generated (D : ℕ) :
    (⨆ k, windowInfo A (outerWindow D k)) = Reference.exterior A (box D) := by
  refine le_antisymm (iSup_le fun k => window_exterior D k) ?_
  let E := (↑(box D) : Set Site)ᶜ
  have hE : Measurable[⨆ k, windowInfo A (outerWindow D k)] (E.domRestrict
      (π := fun _ => A)) := by
    let _ : MeasurableSpace (Site → A) := ⨆ k, windowInfo A (outerWindow D k)
    refine Measurable.of_eval fun i => ?_
    let k := ⌈‖i.val‖⌉₊
    have hi : i.val ∈ outerWindow D k :=
      Finset.mem_sdiff.mpr ⟨mem_box_norm.mpr (Nat.le_ceil _),i.property⟩
    have hm : Measurable[windowInfo A (outerWindow D k)]
        ((outerWindow D k).restrict (π := fun _ => A)) := comap_measurable _
    exact ((measurable_pi_apply (⟨i.val,hi⟩ : ↥(outerWindow D k))).comp hm).mono
      (le_iSup (fun k => windowInfo A (outerWindow D k)) k) le_rfl
  exact hE.comap_le

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ B : ℝ} {m n D : ℕ} (v : Model Q Δ m A)

theorem remote_condExp (hB : 0 ≤ B) (hD : 16*(n+1) ≤ D)
    (f : (↥(box n) → A) → ℝ)
    (hf : (v.cylinder f).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ) :
    ‖(condExpL2 ℝ ℝ (exterior_le (A := A) D) ((Hilbert.tests v.q).expand (box n) f) :
        Hilbert v.q)‖ ≤
      (16*((n:ℝ)+1))^B * (D:ℝ)^(-B) * ‖(Hilbert.tests v.q).expand (box n) f‖ := by
  let F := (Hilbert.tests v.q).expand (box n) f
  let K := (16*((n:ℝ)+1))^B * (D:ℝ)^(-B) * ‖F‖
  let u := fun k => windowInfo A (outerWindow D k)
  let hu (k : ℕ) := (window_exterior (A := A) D k).trans (exterior_le D)
  let Y : Hilbert v.q := condExpL2 ℝ ℝ (exterior_le D) F
  let y (k : ℕ) : Hilbert v.q := condExpL2 ℝ ℝ (hu k) F
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hy (k : ℕ) : ‖y k‖ ≤ K := by
    let T := outerWindow D k
    have hT : Disjoint (box D) T := Finset.disjoint_left.mpr fun j hj hj' =>
      (Finset.mem_sdiff.mp hj').2 hj
    have hloc : y k = (source v.fixed).localize T F := by
      have hA := (Lp.memLp F).condExpL2_ae_eq_condExp (𝕜 := ℝ) (hu k)
      rw [Lp.toLp_coeFn] at hA
      exact Lp.ext (hA.trans (Meet.Terminal.localize_ae v.fixed T F).symm)
    have hm : AEStronglyMeasurable[u k] (y k) v.q.toMeasure :=
      mem_lpMeas_iff_aestronglyMeasurable.mp (condExpL2 ℝ ℝ (hu k) F).property
    have hpair := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) (hu k) F (y k) hm
    change ⟪y k,y k⟫ = ⟪F,y k⟫ at hpair
    have hsq : ‖y k‖ ^ 2 = |⟪F,y k⟫| := by
      rw [← hpair,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)]
    have hb : ‖y k‖ ^ 2 ≤ K * ‖y k‖ := by
      rw [hsq,hloc,Sample.localize_apply,Sample.projection]
      exact remote_table v hB hD f hf hT _
    rcases (norm_nonneg (y k)).eq_or_lt with hz | hp
    · rw [← hz]
      exact hK
    rw [sq] at hb
    exact le_of_mul_le_mul_right hb hp
  have hmono : Monotone u := by
    intro i j hij
    apply window_le
    intro x hx
    obtain ⟨hi,hd⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr
      ⟨mem_box_norm.mpr ((mem_box_norm.mp hi).trans (by exact_mod_cast hij)),hd⟩
  have hgen : ∀ H : (Site → A) → ℝ, Measurable[Reference.exterior A (box D)] H →
      ∃ G, Measurable[⨆ k, u k] G ∧ H =ᵐ[v.q.toMeasure] G := by
    intro H hH
    refine ⟨H,?_,Filter.EventuallyEq.rfl⟩
    rwa [exterior_generated (A := A) D]
  have hlim := Recovery.Separation.Fill.Limit.converges v.q.toMeasure hmono
    (exterior_le D) (window_exterior (A := A) D) hgen (Lp.memLp F)
  have hsquare (k : ℕ) : ‖Y - y k‖ ^ 2 =
      ∫ σ, ((v.q.toMeasure[F | Reference.exterior A (box D)]) σ -
        (v.q.toMeasure[F | u k]) σ)^2 ∂v.q.toMeasure := by
    have hY := (Lp.memLp F).condExpL2_ae_eq_condExp (𝕜 := ℝ) (exterior_le D)
    have hy₀ := (Lp.memLp F).condExpL2_ae_eq_condExp (𝕜 := ℝ) (hu k)
    rw [Lp.toLp_coeFn] at hY hy₀
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub Y (y k),hY,hy₀] with σ h₁ h₂ h₃
    change Y σ = _ at h₂
    change y k σ = _ at h₃
    rw [Real.inner_apply,h₁,Pi.sub_apply,h₂,h₃,pow_two]
  have hdist : Tendsto (fun k => ‖Y - y k‖) atTop (𝓝 0) := by
    have hs := hlim.congr fun k => (hsquare k).symm
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt
  change ‖Y‖ ≤ K
  rw [← zero_add K]
  refine ge_of_tendsto' (hdist.add_const K) fun k => ?_
  calc
    ‖Y‖ = ‖(Y - y k) + y k‖ := by rw [sub_add_cancel]
    _ ≤ ‖Y - y k‖ + ‖y k‖ := norm_add_le _ _
    _ ≤ ‖Y - y k‖ + K := add_le_add (le_refl _) (hy k)

theorem remote_prediction (hB : 0 ≤ B) (hD : 16*(n+1) ≤ D)
    (f : (↥(box n) → A) → ℝ)
    (hf : (v.cylinder f).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ) :
    let F := (Hilbert.tests v.q).expand (box n) f
    lpNorm (v.q.toMeasure[F | Reference.exterior A (box D)]) 2 v.q.toMeasure ≤
      (16*((n:ℝ)+1))^B * (D:ℝ)^(-B) * ‖F‖ := by
  intro F
  have hF := (Lp.memLp F).condExpL2_ae_eq_condExp (𝕜 := ℝ) (exterior_le D)
  rw [Lp.toLp_coeFn] at hF
  rw [← toReal_eLpNorm,← eLpNorm_congr_ae hF,← Lp.norm_def]
  exact remote_condExp v hB hD f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
