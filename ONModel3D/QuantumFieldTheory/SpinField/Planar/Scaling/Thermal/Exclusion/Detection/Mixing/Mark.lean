module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Inspection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Reweight.Kernel
import Mathlib.Probability.Independence.InfinitePi

/-! Conditional independence of events reading disjoint lattice
regions. Given the spins the events use disjoint sets of marks in
the same two-color product experiment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory ProbabilityTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Mark Sample Local uniform sample kernel kernel_apply measurable_sample_at
  chance weighted_probability)
open NonGaussian (betaChi)
open Wall (vacuum)

variable {S T : Set Site} {E F : Set Sample}

private def coordinates (S : Set Site) : Set (Fin 2 × LatticeBond) :=
  {i | i.2.1 ∈ S}

private theorem reads (h : Local S E) (J : LatticeBond → ℝ) (σ : SpinConfiguration 2) :
    MeasurableSet[MeasurableSpace.comap (fun w : Mark => fun i : coordinates S => w i.val)
      inferInstance] (sample J σ ⁻¹' E) := by
  classical
  let fill := fun (u : coordinates S → unitInterval) (i : Fin 2 × LatticeBond) =>
    if hi : i ∈ coordinates S then u ⟨i,hi⟩ else 0
  have hm : Measurable fill := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i ∈ coordinates S
    · simpa only [fill,dite_eq_left hi] using measurable_pi_apply (X := fun _ : coordinates S =>
        unitInterval) ⟨i,hi⟩
    · simpa only [fill,dite_eq_right hi] using
        (measurable_const : Measurable (fun _ : coordinates S → unitInterval => (0:unitInterval)))
  refine ⟨fill ⁻¹' (sample J σ ⁻¹' E), hm (measurable_sample_at J σ h.measurable),?_⟩
  ext w
  refine h.agree _ _ (fun _ _ => rfl) ?_
  intro i e he _
  have hi : (i,e) ∈ coordinates S := he
  simp only [sample,fill,dite_eq_left hi]

theorem chance_inter (hE : Local S E) (hF : Local T F) (hd : Disjoint S T)
    (J : LatticeBond → ℝ) (σ : SpinConfiguration 2) :
    chance J (E ∩ F) σ = chance J E σ * chance J F σ := by
  have hdis : Disjoint (coordinates S) (coordinates T) :=
    Set.disjoint_left.mpr fun _ hs ht => Set.disjoint_left.mp hd hs ht
  have h : iIndepFun (fun i (w : Mark) => w i) uniform :=
    iIndepFun_infinitePi (P := fun _ => volume)
      (X := fun _ (x : unitInterval) => x) (fun _ => measurable_id)
  have hi := h.indepFun_set _ _ hdis (fun i => measurable_pi_apply i)
  rw [chance,chance,chance,kernel_apply _ _ (hE.measurable.inter hF.measurable),
    kernel_apply _ _ hE.measurable,kernel_apply _ _ hF.measurable,Set.preimage_inter,
    hi.meas_inter (reads hE J σ) (reads hF J σ),ENNReal.toReal_mul]

theorem source_real (p : Wall.Pair) (hE : MeasurableSet E) :
    (source p).real E =
      ∫ σ, p.source σ * chance (fun _ => betaChi) E σ ∂vacuum :=
  weighted_probability (fun _ => betaChi) (PhaseDiagram.XY.freeState betaChi) hE
    p.source_measurable p.source_nonneg

theorem source_inter (p : Wall.Pair) (hE : Local S E) (hF : Local T F) (hd : Disjoint S T) :
    (source p).real (E ∩ F) =
      ∫ σ, p.source σ * (chance (fun _ => betaChi) E σ * chance (fun _ => betaChi) F σ)
        ∂vacuum := by
  rw [source_real p (hE.measurable.inter hF.measurable)]
  simp_rw [chance_inter hE hF hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
