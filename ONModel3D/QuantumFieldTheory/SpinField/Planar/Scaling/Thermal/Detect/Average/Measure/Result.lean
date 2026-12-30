module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Measure.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power

/-! Integrability of information as the reporting precision moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Measurable

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Measurable

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Budget.Trial Budget.Trial.Magnetic

variable {T : Type} [MeasurableSpace T] {v : T → Site → ℝ}

/-- The density of the moving labels, with the noise read at fixed coordinates. -/
theorem measurable_moving (ν : Channel.State) (X : ℝ) (U J : Finset Site) {W : Finset Site}
    {D : Finset White.Tag} (hd : ∀ j ∈ D, j.1 ∉ W) (A : Finset Magnetic.Tag)
    (hv : ∀ z ∈ W, Measurable fun t => v t z) :
    Measurable fun q : T × Magnetic.Sample =>
      Trial.Magnetic.density β ν X U J (D ∪ tags W (v q.1)) A (still W q.2) := by
  let F (r : (T × Magnetic.Sample) × Pattern 2 (U \ J)) : Magnetic.Sample :=
    Magnetic.fill (U \ J) (still W r.1.2,r.2)
  have hF : Measurable F := (Magnetic.measurable_fill (U \ J)).comp
    (((measurable_still W).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hσ : Measurable fun r => (F r).1.1 := (measurable_fst.comp measurable_fst).comp hF
  have he (z : Site) (hz : z ∈ W) :
      Measurable fun r => Ramp.White.entry X (z,v r.1.1 z) (F r).1 := by
    have h₀ (r : (T × Magnetic.Sample) × Pattern 2 (U \ J)) (x : ℝ) :
        (F r).1.2 (z,x) = r.1.2.1.2 (z,0) := by
      change r.1.2.1.2 (if z ∈ W then (z,0) else (z,x)) = _
      rw [ite_eq_left hz]
    unfold Ramp.White.entry White.score
    simp only [h₀]
    refine Finset.measurable_fun_sum _ fun k _ => ?_
    have h₁ : Measurable fun r : (T × Magnetic.Sample) × Pattern 2 (U \ J) =>
        Real.sqrt (v r.1.1 z / X) * Channel.signal z (F r).1.1 k :=
      (((hv z hz).comp (measurable_fst.comp measurable_fst)).div_const X).sqrt.mul
        ((measurable_pi_apply k).comp ((Channel.continuous_signal z).measurable.comp hσ))
    have h₂ : Measurable fun r : (T × Magnetic.Sample) × Pattern 2 (U \ J) =>
        r.1.2.1.2 (z,(0 : ℝ)) k :=
      (measurable_pi_apply k).comp ((measurable_pi_apply (z,(0 : ℝ))).comp
        (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))))
    exact (h₁.mul h₂).sub ((h₁.pow_const 2).div_const 2)
  have hw : Measurable fun r => Trial.Magnetic.weight β ν X U (D ∪ tags W (v r.1.1)) A (F r) := by
    simp only [Trial.Magnetic.weight,White.weight,tags_sum X hd]
    exact (((Budget.continuous_actual ν U).measurable.comp hσ).mul
      ((Finset.measurable_fun_sum D fun j _ =>
        (White.measurable_entry X j).comp (measurable_fst.comp hF)).add
          (Finset.measurable_fun_sum W he)).exp).mul ((measurable_factor A).comp hF)
  exact (hw.stronglyMeasurable.integral_prod_right' (ν := reference 2 (U \ J))).measurable

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open Budget.Trial Shell
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report

variable {T : Type} [MeasurableSpace T] {v : T → Site → ℝ} {ν : Channel.State}
    {U J P W : Finset Site} {D : Finset White.Tag} {A : Finset Magnetic.Tag}

theorem gain_measurable (ν : Channel.State) (X : ℝ) (U J P : Finset Site)
    (hd : ∀ j ∈ D, j.1 ∉ W) (A : Finset Magnetic.Tag) (hv : ∀ z ∈ W, Measurable fun t => v t z) :
    Measurable fun q : T × Magnetic.Sample =>
      gain β ν X U J P (D ∪ tags W (v q.1)) A (still W q.2) := by
  have h (J' : Finset Site) (A' : Finset Magnetic.Tag) := measurable_moving (β := β) ν X U J' hd A' hv
  exact (((h (J ∪ P) A).div (h (J ∪ P) ∅)).div ((h J A).div (h J ∅))).log

theorem gain_on (X : ℝ) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    Magnetic.On (J ∪ P) D A (gain β ν X U J P D A) := by
  intro p q h₁ h₂ h₃
  have h₀ : ∀ j ∈ (∅ : Finset Magnetic.Tag), j.2.1 ⊆ U := fun j hj => absurd hj (notMem_empty j)
  have h₄ : ∀ x ∈ J, p.1.1 x = q.1.1 x := fun x hx => h₁ x (mem_union_left _ hx)
  have h₅ : ∀ j ∈ (∅ : Finset Magnetic.Tag), p.2 j = q.2 j := fun j hj => absurd hj (notMem_empty j)
  simp only [gain,Trial.Magnetic.evidence]
  rw [Trial.Magnetic.density_on ν X (J ∪ P) hd ha p q h₁ h₂ h₃,
    Trial.Magnetic.density_on ν X (J ∪ P) hd h₀ p q h₁ h₂ h₅,
    Trial.Magnetic.density_on ν X J hd ha p q h₄ h₂ h₃, Trial.Magnetic.density_on ν X J hd h₀ p q h₄ h₂ h₅]

/-- The information of all windows as a mean over fixed coordinates. -/
theorem cmi_still (hν : ResamplesWindow β U ν) (X : ℝ) (hp : P ⊆ U) (hj : J ⊆ U)
    (hw : W ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (hn : ∀ j ∈ D, j.1 ∉ W)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (v : Site → ℝ) :
    cmi (Magnetic.H ν X) (Magnetic.old (truth P))
        (Magnetic.old (White.labels J (D ∪ tags W v))) (Magnetic.fresh A) =
      ∫ p, gain β ν X U J P (D ∪ tags W v) A (still W p) *
        Trial.Magnetic.density β ν X U (J ∪ P) (D ∪ tags W v) A (still W p) ∂Magnetic.base := by
  have hd' : ∀ j ∈ D ∪ tags W v, j.1 ∈ U := by
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact hd j h
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact hw hz
  have hm : Measurable (gain β ν X U J P (D ∪ tags W v) A) :=
    (((Trial.Magnetic.measurable_density ..).div (Trial.Magnetic.measurable_density ..)).div
      ((Trial.Magnetic.measurable_density ..).div (Trial.Magnetic.measurable_density ..))).log
  have ho := gain_on (β := β) (ν := ν) (J := J) (P := P) X hd' ha
  have hf := (Trial.Magnetic.law_density X hν (union_subset hj hp) hd' ha (Subset.refl A)).formula _ hm
    (Magnetic.on_iff.mp ho)
  simp only [Real.exp_log (Trial.Magnetic.density_pos ..)] at hf
  rw [cmi_windows hν X hp hj hd' ha,hf]
  exact integral_still hn (hm.mul (Trial.Magnetic.measurable_density ..)) fun p q h₁ h₂ h₃ =>
    congrArg₂ (· * ·) (ho p q h₁ h₂ h₃) (Trial.Magnetic.density_on ν X (J ∪ P) hd' ha p q h₁ h₂ h₃)

/-- Any measurable motion of the precisions on W, for any finite measure on
the parameter. The old record L has no white reading at a site of W. -/
theorem integrable_panel (hν : ResamplesWindow β U ν) (X : ℝ) {L : Finset Label}
    (hp : P ⊆ U) (hl : sites L ⊆ U) (hw : W ⊆ U) (hn : ∀ j ∈ L.toRight, j.1 ∉ W)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hv : ∀ z ∈ W, Measurable fun t => v t z)
    (κ : Measure T) [IsFiniteMeasure κ] :
    Integrable (fun t : T => cmi (Magnetic.H ν X) (Magnetic.old (truth P))
      (Magnetic.old (L ∪ (Panel.mk W (v t)).read)) (Magnetic.fresh A)) κ := by
  have hs (l : Label) (h : l ∈ L) : Sum.elim id Prod.fst l ∈ U := hl (mem_image_of_mem _ h)
  have hj : L.toLeft ⊆ U := fun x hx => hs (.inl x) (mem_toLeft.mp hx)
  have hd : ∀ j ∈ L.toRight, j.1 ∈ U := fun j hx => hs (.inr j) (mem_toRight.mp hx)
  have he (t : T) : L ∪ (Panel.mk W (v t)).read =
      White.labels L.toLeft (L.toRight ∪ tags W (v t)) := by
    have h : White.labels L.toLeft L.toRight = L := Shell.labels_eq L
    conv_lhs => rw [← h]
    rw [White.labels,White.labels,image_union,union_assoc,tags,image_image]
    rfl
  let G (t : T) := ∫ p, gain β ν X U L.toLeft P (L.toRight ∪ tags W (v t)) A (still W p) *
    Trial.Magnetic.density β ν X U (L.toLeft ∪ P) (L.toRight ∪ tags W (v t)) A (still W p) ∂Magnetic.base
  have hG : StronglyMeasurable G :=
    ((gain_measurable ν X U L.toLeft P hn A hv).mul
      (measurable_moving ν X U (L.toLeft ∪ P) hn A hv)).stronglyMeasurable.integral_prod_right'
  refine Integrable.of_bound (C := 2 * (A.card * Real.log 2))
    (hG.aestronglyMeasurable.congr (.of_forall fun t => ?_)) (.of_forall fun t => ?_)
  · dsimp only
    rw [he t]
    exact (cmi_still hν X hp hj hw hd hn ha (v t)).symm
  · rw [he t,cmi_windows hν X hp hj (fun j hx => (mem_union.mp hx).elim (hd j) fun h => by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact hw hz) ha]
    refine (norm_integral_le_of_norm_le_const (.of_forall fun p =>
      (Real.norm_eq_abs _).trans_le (gain_bound ..))).trans_eq ?_
    rw [probReal_univ,mul_one]

/-- One height of a shell, with all others fixed. -/
theorem integrable_cmi {n B : ℕ} {M δ m : ℝ} (g : Problem n M δ m B) (X : ℝ)
    (hb : 0 < B) (hδ : 0 < δ) (i : Fin n)
    {u : Fin n → ℝ} (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n))
    {A : Finset Magnetic.Tag} (ha : ∀ j ∈ A, j.2.1 ⊆ g.center i) :
    IntegrableOn (fun t : ℝ =>
      cmi (Magnetic.H (Shell.Problem.μ β g) X) (Magnetic.old (truth g.P))
        (Magnetic.old (g.seen (i.val+1) (Function.update u i t))) (Magnetic.fresh A))
      (Set.Icc (0:ℝ) 1) := by
  let S := g.passed (i.val + 1)
  let v (t : ℝ) (z : Site) : ℝ := (g.Y u).weight z + (t - u i) * g.d z i
  have hS : S ⊆ g.S := by
    classical exact filter_subset _ _
  have hA : ∀ j ∈ A, j.2.1 ⊆ g.W := fun j hj =>
    (ha j hj).trans ((g.middle_seen hδ i).trans ((g.ring_outer hδ i).trans sdiff_subset))
  have he (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      g.seen (i.val+1) (Function.update u i t) = truth g.J ∪ (Panel.mk S (v t)).read :=
    congrArg (truth g.J ∪ ·) (image_congr fun z hz => congrArg (fun x => (Sum.inr (z,x) : Label))
      (g.motion.affine u hu i t ht z (hS hz)))
  have h := integrable_panel (v := v) (W := S) (A := A) (L := truth g.J) (Shell.Problem.resamples (β := β) g hb) X
    g.P_local (by rw [sites_truth]; exact g.jin) (hS.trans g.sin) (fun j hj => by
      obtain ⟨x,_,hx⟩ := mem_image.mp (mem_toRight.mp hj)
      cases hx) hA
    (fun z _ => ((measurable_id.sub_const (u i)).mul_const (g.d z i)).const_add _)
    (volume.restrict (Set.Icc (0:ℝ) 1))
  refine h.congr ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t ht => ?_))
  dsimp only
  rw [he t ht]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Measurable
end
