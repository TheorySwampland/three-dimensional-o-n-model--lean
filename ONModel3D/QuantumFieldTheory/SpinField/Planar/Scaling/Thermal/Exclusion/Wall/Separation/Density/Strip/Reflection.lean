module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Energy
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Cap

/-! Reflection through an exterior cap controls the insertion on
arbitrary signed bounded readings by their vacuum square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (reflected free_at_chi)
open PhaseDiagram.XY (freeState)
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Shell.Slide
open Stress.Fixed.Construction Stress.Fixed.Construction.Transfer
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {B C : ℝ} {i : Fin 3} {r : ℕ} {x y : Site} {X Y A : Reading}
    {E : Finset Site}

private theorem pair_le_energy (hA : IsBoundedObservable A) (k : Fin 3) (c : ℤ) :
    pair (freeState betaChi) k c A A ≤ ∫ σ, A σ ^ 2 ∂vacuum := by
  have hF := bounded_flip hA k c
  have he : (∫ σ, Stress.Fixed.Shell.Slide.flip k c A σ ^ 2 ∂vacuum) = ∫ σ, A σ ^ 2 ∂vacuum := by
    have hm := (Normal.axis k).mirror_preserving (reflected free_at_chi).1 (2*c)
    have hi := integral_map hm.aemeasurable (hA.1.pow_const 2).aestronglyMeasurable
    rw [hm.map_eq] at hi
    exact hi.symm
  have hi : Integrable (fun σ => A σ ^ 2) vacuum := by
    simpa only [sq] using (hA.mul hA).integrable (freeState betaChi)
  have hj : Integrable (fun σ => Stress.Fixed.Shell.Slide.flip k c A σ ^ 2) vacuum := by
    simpa only [sq] using (hF.mul hF).integrable (freeState betaChi)
  have h := OrderedPhase.Wick.abs_integral_mul_le_sqrt hi hj
  change (∫ σ, A σ * Stress.Fixed.Shell.Slide.flip k c A σ ∂vacuum) ≤ _
  apply (le_abs_self _).trans
  simpa only [he,← sq,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] using h

theorem Cap.square (h : Cap r x y E) (hx : AtSite r B x X) (hy : AtSite r B y Y)
    (hp : Price 2 r B C) (hC : 0 ≤ C) (hh : x i + 16*r < y i)
    (hA : IsBoundedObservable A) (hs : DependsOn A (E : Set Site)) :
    (∫ σ, (X*Y) σ * A σ ∂vacuum)^2 ≤ C * ∫ σ, A σ ^ 2 ∂vacuum := by
  have hu := (reflected free_at_chi).1
  obtain ⟨k,c,hd⟩ := h
  change raw (freeState betaChi) (X*Y) A ^ 2 ≤ _
  rcases hd with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
  · have ha : Local (upper k c) A := ⟨hA,E,E.finite_toSet,h₃,hs⟩
    have hz : Local (lower k c) (X*Y) :=
      local_mul (hx.low (by omega)) (hy.low (by omega))
    exact (pair_sq_le hu (le_refl c) hz ha).trans
      (mul_le_mul (low_price hx hy hp hh h₁ h₂) (pair_le_energy hA k c) (ha.nonneg hu le_rfl) hC)
  obtain ⟨b,hd,hZ,hb⟩ := hx.together hy hp hh h₁ h₂ h₃
  have ha : Local (lower k b) A := ⟨hA,E,E.finite_toSet,hd,hs⟩
  rw [raw_comm,mul_comm C]
  exact (pair_sq_le hu (le_refl b) ha hZ).trans
    (mul_le_mul (pair_le_energy hA k b) hb (hZ.nonneg hu le_rfl)
      (integral_nonneg fun _ => sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
