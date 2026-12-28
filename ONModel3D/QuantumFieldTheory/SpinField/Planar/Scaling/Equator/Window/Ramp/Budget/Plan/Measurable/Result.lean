module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable.Joint

/-!
# Integrability in the precisions of a panel

When the precisions of a panel move, all labels of its readings change. The
information about a set of true spins in a fixed finite collection of magnetic
windows is bounded, and it is measurable in the precisions. Hence it is
integrable for any finite measure on the parameter. Two cases are stated: one
height of a shell, and a panel whose precisions grow by a common factor.
-/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable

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
      gain ν X U J P (D ∪ tags W (v q.1)) A (still W q.2) := by
  have h (J' : Finset Site) (A' : Finset Magnetic.Tag) := measurable_moving ν X U J' hd A' hv
  exact (((h (J ∪ P) A).div (h (J ∪ P) ∅)).div ((h J A).div (h J ∅))).log

theorem gain_on (X : ℝ) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    Magnetic.On (J ∪ P) D A (gain ν X U J P D A) := by
  intro p q h₁ h₂ h₃
  have h₀ : ∀ j ∈ (∅ : Finset Magnetic.Tag), j.2.1 ⊆ U := fun j hj => absurd hj (notMem_empty j)
  have h₄ : ∀ x ∈ J, p.1.1 x = q.1.1 x := fun x hx => h₁ x (mem_union_left _ hx)
  have h₅ : ∀ j ∈ (∅ : Finset Magnetic.Tag), p.2 j = q.2 j := fun j hj => absurd hj (notMem_empty j)
  simp only [gain,Magnetic.evidence]
  rw [Magnetic.density_on ν X (J ∪ P) hd ha p q h₁ h₂ h₃,
    Magnetic.density_on ν X (J ∪ P) hd h₀ p q h₁ h₂ h₅,
    Magnetic.density_on ν X J hd ha p q h₄ h₂ h₃, Magnetic.density_on ν X J hd h₀ p q h₄ h₂ h₅]

/-- The information of all windows as a mean over fixed coordinates. -/
theorem cmi_still (hν : ResamplesWindow betaChi U ν) (X : ℝ) (hp : P ⊆ U) (hj : J ⊆ U)
    (hw : W ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (hn : ∀ j ∈ D, j.1 ∉ W)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (v : Site → ℝ) :
    cmi (Magnetic.H ν X) (Magnetic.old (truth P))
        (Magnetic.old (White.labels J (D ∪ tags W v))) (Magnetic.fresh A) =
      ∫ p, gain ν X U J P (D ∪ tags W v) A (still W p) *
        Magnetic.density ν X U (J ∪ P) (D ∪ tags W v) A (still W p) ∂Magnetic.base := by
  have hd' : ∀ j ∈ D ∪ tags W v, j.1 ∈ U := by
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact hd j h
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact hw hz
  have hm : Measurable (gain ν X U J P (D ∪ tags W v) A) :=
    (((Magnetic.measurable_density ..).div (Magnetic.measurable_density ..)).div
      ((Magnetic.measurable_density ..).div (Magnetic.measurable_density ..))).log
  have ho := gain_on (ν := ν) (J := J) (P := P) X hd' ha
  have hf := (Magnetic.law_density X hν (union_subset hj hp) hd' ha (Subset.refl A)).formula _ hm
    (Magnetic.on_iff.mp ho)
  simp only [Real.exp_log (Magnetic.density_pos ..)] at hf
  rw [cmi_windows hν X hp hj hd' ha,hf]
  exact integral_still hn (hm.mul (Magnetic.measurable_density ..)) fun p q h₁ h₂ h₃ =>
    congrArg₂ (· * ·) (ho p q h₁ h₂ h₃) (Magnetic.density_on ν X (J ∪ P) hd' ha p q h₁ h₂ h₃)

/-- Any measurable motion of the precisions on W, for any finite measure on
the parameter. The old record L has no white reading at a site of W. -/
theorem integrable_panel (hν : ResamplesWindow betaChi U ν) (X : ℝ) {L : Finset Label}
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
  let G (t : T) := ∫ p, gain ν X U L.toLeft P (L.toRight ∪ tags W (v t)) A (still W p) *
    Magnetic.density ν X U (L.toLeft ∪ P) (L.toRight ∪ tags W (v t)) A (still W p) ∂Magnetic.base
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

/-- A panel whose precisions grow by the common factor 1 + t. -/
theorem integrable_scaled (hν : ResamplesWindow betaChi U ν) (X a : ℝ) {L : Finset Label}
    (hp : P ⊆ U) (hl : sites L ⊆ U) (hw : W ⊆ U) (hn : Disjoint (sites L) W)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    IntegrableOn (fun t : ℝ => cmi (Magnetic.H ν X) (Magnetic.old (truth P))
      (Magnetic.old (L ∪ (Panel.mk W (fun _ => (1+t)*a)).read)) (Magnetic.fresh A))
      (Set.Icc (0:ℝ) 1) :=
  integrable_panel (v := fun t _ => (1+t)*a) hν X hp hl hw
    (fun _ hj => disjoint_left.mp hn
      (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toRight.mp hj))) ha
    (fun _ _ => (measurable_id.const_add 1).mul_const a) _

/-- One height of a shell, with all others fixed. -/
theorem integrable_cmi {n B : ℕ} {M δ m : ℝ} (g : Problem n M δ m B) (X : ℝ)
    (hb : 0 < B) (hδ : 0 < δ) (i : Fin n)
    {u : Fin n → ℝ} (hu : u ∈ cube (Fin n))
    {A : Finset Magnetic.Tag} (ha : ∀ j ∈ A, j.2.1 ⊆ g.center i) :
    IntegrableOn (fun t : ℝ =>
      cmi (Magnetic.H g.μ X) (Magnetic.old (truth g.P))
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
  have h := integrable_panel (v := v) (W := S) (A := A) (L := truth g.J) (g.resamples hb) X
    g.P_local (by rw [sites_truth]; exact g.jin) (hS.trans g.sin) (fun j hj => by
      obtain ⟨x,_,hx⟩ := mem_image.mp (mem_toRight.mp hj)
      cases hx) hA
    (fun z _ => ((measurable_id.sub_const (u i)).mul_const (g.d z i)).const_add _)
    (volume.restrict (Set.Icc (0:ℝ) 1))
  refine h.congr ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t ht => ?_))
  dsimp only
  rw [he t ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable
end
