module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Translate

/-! Transfer the same estimate to the physical phase of a translated report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer

open Critical Filter MeasureTheory ProbabilityTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band (domain)
open Recovery.Layer.Band.Tree (coins coins_mass)
open Stress.Fixed.Gap.Report (Test)
open scoped Topology Classical ProbabilityTheory

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {o : Site} {L m n : ℕ} {Q : Sensor A 0 L} {ν : ProbabilityMeasure Ω}


open Recovery.Layer.Band.Tree (outer panel extra glue extract extract_glue extra_glue glue_extract)
open UniqueCFT.Report (Law)
open Finset

open Block (region)
variable {S : Finset Site} {x : Site}
    {I : Type} [Fintype I] (e : I ≃ (↥(outer m n) → A))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype I] in
theorem shift_region : -o+x ∈ region 0 L S ↔ x ∈ region o L S := by
  rw [Block.mem_region,Block.mem_region]
  have he : Block.index 0 L (-o+x) = Block.index o L x := by
    funext i
    simp only [Block.index,Pi.add_apply,Pi.zero_apply,Pi.neg_apply,neg_zero,zero_add,
      sub_eq_neg_add]
  rw [he]

def placed (Q : Sensor A 0 L) (o : Site) (i : I) : Observable :=
  likelihood Q m n (e i) ∘ StatisticalMechanics.shift o

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype I] in
theorem placed_measurable (Q : Sensor A 0 L) (o : Site) (i : I) :
    Measurable (placed e Q o i) :=
  (show Measurable (likelihood Q m n (e i)) from
    measurable_prod _ (fun _ _ => Q.measurable _ _)).comp (continuous_shift _).measurable

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype I] in
theorem placed_support (Q : Sensor A 0 L) (o : Site) (i : I) :
    DependsOn (placed e Q o i) (region o L (box n) : Set Site) := by
  intro σ τ h
  refine prod_congr rfl fun k _ => Q.support _ _ (fun x hx => h (o+x) ?_)
  change o+x ∈ region o L (box n)
  rw [← shift_region,neg_add_cancel_left]
  exact Block.tile_subset (mem_sdiff.mp k.property).1 hx

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem placed_bound (Q : Sensor A 0 L) (o : Site) {X : I → Observable}
    (hb : ∀ i, Test (X i) 2) (σ : Ω) :
    ∑ i, |placed e Q o i σ * X i σ| ≤ 2 := by
  let p := panel Q (outer m n) (StatisticalMechanics.shift o σ)
  have h : ∑ i, placed e Q o i σ = 1 := (e.sum_comp p.mass).trans p.total
  calc
    _ ≤ ∑ i, placed e Q o i σ * 2 := by
      refine sum_le_sum fun i _ => ?_
      have hi : 0 < placed e Q o i σ := p.positive _
      rw [abs_mul,abs_of_pos hi]
      exact mul_le_mul_of_nonneg_left ((hb i).2 σ) hi.le
    _ = _ := by rw [← sum_mul,h,one_mul]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Estimate.shift {d : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (h : Estimate ν (likelihood Q m n) (region 0 L (box m)) (region 0 L (domain n)) d)
    (o : Site) :
    Estimate ν (placed e Q o) (region o L (box m)) (region o L (domain n)) d := by
  intro X Z hx hz hi he hh
  let τ := StatisticalMechanics.shift (N := 2) (-o)
  have hτ : MeasurePreserving τ ν.toMeasure ν.toMeasure := (Threshold.state_of_free hν).stationary _
  let F i := X (e.symm i) ∘ τ
  let G i := Z (e.symm i) ∘ τ
  have hp (i) (σ : Ω) : placed e Q o (e.symm i) (τ σ) = likelihood Q m n i σ := by
    simp only [placed,Function.comp_apply,e.apply_symm_apply]
    exact congrArg _ (show StatisticalMechanics.shift o (τ σ) = σ by
      funext x
      simp only [τ,StatisticalMechanics.shift,neg_add_cancel_left])
  have ht (i) : Measurable fun σ => placed e Q o i σ * X i σ :=
    (placed_measurable e Q o i).mul (hx i).1
  have hav {f : Observable} (hf : Measurable f) :
      (∫ σ, f (τ σ) ∂ν.toMeasure) = ∫ σ, f σ ∂ν.toMeasure := by
    rw [← integral_map hτ.aemeasurable hf.aestronglyMeasurable,hτ.map_eq]
  have hn (i) : (∫ σ, likelihood Q m n i σ * F i σ ∂ν.toMeasure) = 0 := by
    refine Eq.trans ?_ ((hav (ht (e.symm i))).trans (hh _))
    exact integral_congr_ae (.of_forall fun σ => by simp only [F,Function.comp_apply,hp])
  have hv := h F G (fun _ => (hx _).comp hτ.measurable) (fun _ => (hz _).comp hτ.measurable)
    (fun _ _ _ ha => hi _ (fun x hx => ha _ (shift_region.mpr hx)))
    (fun _ _ _ ha => he _ (fun x hx => ha _ (shift_region.not.mpr hx))) hn
  rw [← e.symm.sum_comp (fun i => ∫ σ, placed e Q o i σ * X i σ * Z i σ ∂ν.toMeasure)]
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun i _ => ?_))) hv
  refine (hav ((ht (e.symm i)).mul (hz (e.symm i)).1)).symm.trans ?_
  exact integral_congr_ae (.of_forall fun σ => by simp only [Pi.mul_apply,F,G,Function.comp_apply,hp])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer
end
