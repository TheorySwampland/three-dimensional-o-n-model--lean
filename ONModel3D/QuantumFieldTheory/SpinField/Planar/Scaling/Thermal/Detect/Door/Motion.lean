module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Graph

/-! Translation and reflection of the deletion factors in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

open OrderedPhase.Wall (MapsBonds axisReflection_mapsBonds)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {θ : Site → Site}
  {D : Finset LatticeBond} {A : Finset Site}

private theorem push_inj (h : MapsBonds θ) (hi : Function.Injective θ) :
    Function.Injective (fun e => (h e).choose) := by
  have hs (e : LatticeBond) :
      Sym2.map θ s(e.1, target e) = s((h e).choose.1, target (h e).choose) := by
    rw [Sym2.map_mk, Sym2.eq_iff]
    rcases (h e).choose_spec with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨h₁,h₂⟩
    · exact Or.inr ⟨h₁,h₂⟩
  intro e f he
  apply Scalar.symEdge_injective
  apply Sym2.map.injective hi
  change (h e).choose = (h f).choose at he
  exact (hs e).trans (by rw [he]; exact (hs f).symm)

theorem tilt_push (h : MapsBonds θ) (hi : Function.Injective θ)
    (D : Finset LatticeBond) (σ : SpinConfiguration 2) :
    tilt β D (σ ∘ θ) = tilt β (push h D) σ := by
  simp only [tilt, bondTilt_apply, push, Finset.sum_image (push_inj h hi).injOn]
  refine congrArg Real.exp (congrArg Neg.neg (Finset.sum_congr rfl fun e _ => ?_))
  rw [bondValue_apply, bondValue_apply, Function.comp_apply, Function.comp_apply]
  have hd := (h e).choose_spec
  generalize (h e).choose = d at hd ⊢
  rcases hd with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂,real_inner_comm]

theorem factor_push (h : MapsBonds θ) (hi : Function.Injective θ)
    (hm : MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ θ) ν.toMeasure ν.toMeasure)
    (D : Finset LatticeBond) (σ : SpinConfiguration 2) :
    factor β ν D (σ ∘ θ) = factor β ν (push h D) σ := by
  have he := integral_map hm.aemeasurable (continuous_tilt (β := β) D).aestronglyMeasurable
  rw [hm.map_eq] at he
  simp only [tilt_push h hi] at he
  rw [factor, factor, he, tilt_push h hi]

theorem factor_translate (hν : Row β ν)
    (a : Site) (D : Finset LatticeBond) (σ : SpinConfiguration 2) :
    factor β ν D (QFTInfra.Lattice.MaximalCorrelation.translate a σ) =
      factor β ν (push (shift_mapsBonds a) D) σ :=
  factor_push (shift_mapsBonds a) (add_right_injective a)
    (hν.reflected.stationary a) D σ

theorem factor_reflect (hν : Row β ν)
    (i : Fin 3) (k : ℤ) (D : Finset LatticeBond) (σ : SpinConfiguration 2) :
    factor β ν D (σ ∘ axisReflection i k) =
      factor β ν (push (axisReflection_mapsBonds i k) D) σ := by
  have hc : Critical.HasCubicSymmetry ν := hν.reflected.cubic
  have hinv : Function.Involutive (axisReflection i k) := by
    intro x
    funext j
    by_cases h : j = i <;> simp [axisReflection, h]
  exact factor_push (θ := axisReflection i k) (axisReflection_mapsBonds i k) hinv.injective
    (hc.axis hν.reflected.stationary i k) D σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door
end
