module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Joint

/-! # Splitting the product of independent dose intervals

The first coordinate is integrated on its full interval with the other
coordinates fixed. This is the order needed when peeling off the first
group of private coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

variable {n : ℕ}

theorem cons_preserving (n : ℕ) :
    MeasurePreserving (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n+1) → ℝ))
      (volume.prod volume) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n+1) → ℝ)) = e.symm := by
    funext p
    exact (Fin.insertNth_zero' p.1 p.2).symm
  rw [he]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _

theorem cons_cube (n : ℕ) :
    (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n+1) → ℝ)) ⁻¹'
      cube (Fin (n+1)) = Set.Icc (0 : ℝ) 1 ×ˢ cube (Fin n) := by
  ext p
  rw [Set.mem_preimage,mem_cube,Set.mem_prod,mem_cube,Fin.forall_fin_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem integral_cube_succ {f : (Fin (n+1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v in cube (Fin (n+1)), f v) =
      ∫⁻ u in cube (Fin n), ∫⁻ t in Set.Icc (0 : ℝ) 1, f (Fin.cons t u) := by
  have hp := cons_preserving n
  have he := (hp.restrict_preimage (measurable_cube _)).lintegral_comp hf
  rw [cons_cube,← Measure.prod_restrict] at he
  exact he.symm.trans (lintegral_prod_symm _ (hf.comp hp.measurable).aemeasurable)

theorem jointDose.doseBound {S : Fin n → Finset Site} {F : Coefficient → ℝ≥0∞} {C : ℝ≥0∞}
    (h : jointDose S F C) (hs : Pairwise fun i j => Disjoint (S i) (S j))
    (hf : Measurable F) : DoseBound C (List.ofFn S) F := by
  induction n generalizing F with
  | zero =>
    rw [List.ofFn_zero]
    intro η
    have hh := h (raw η) (baseRange_raw η)
    have he (u : Fin 0 → ℝ) : shifted S (raw η) u = raw η := by
      funext i
      simp [shifted]
    simp only [he,setLIntegral_const,volume_cube,mul_one] at hh
    exact hh
  | succ n ih =>
    rw [List.ofFn_succ]
    intro i d hd
    have ht : Pairwise fun l m : Fin n => Disjoint (S l.succ) (S m.succ) :=
      fun _ _ hn => hs (fun he => hn (Fin.succ_injective n he))
    refine ih ?_ ht (measurable_integrate i d hf)
    intro a ha
    let p := patch (S 0) (dose i Height.amplitude d 0) a
    have hp := h p (baseRange_patch ha i hd)
    have hm : Measurable (fun u => F (shifted S p u)) := hf.comp (measurable_shifted S p)
    rw [integral_cube_succ hm] at hp
    simp only [p,shifted_cons hs a i d] at hp
    exact hp

theorem jointDose.mono {S : Fin n → Finset Site} {F G : Coefficient → ℝ≥0∞} {C : ℝ≥0∞}
    (h : jointDose S G C) (hle : ∀ a, F a ≤ G a) : jointDose S F C := by
  intro a ha
  exact (lintegral_mono fun _ => hle _).trans (h a ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
