module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Graph

/-! Reindexing deletion factors under lattice translations and reflections.
The positive orientation of a bond may be reversed by a reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

open OrderedPhase.Wall (MapsBonds axisReflection_mapsBonds)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {θ : Site → Site}
  {D : Finset LatticeBond} {A : Finset Site}

def push (h : MapsBonds θ) (D : Finset LatticeBond) : Finset LatticeBond :=
  D.image fun e => (h e).choose

theorem push_endpoints (h : MapsBonds θ) (hd : ∀ e ∈ D, e.1 ∈ A ∧ target e ∈ A)
    (e : LatticeBond) (he : e ∈ push h D) :
    e.1 ∈ A.image θ ∧ target e ∈ A.image θ := by
  obtain ⟨d, hh, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨ha, hb⟩ := hd _ hh
  rcases (h d).choose_spec with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨Finset.mem_image.mpr ⟨_,ha,h₁⟩, Finset.mem_image.mpr ⟨_,hb,h₂⟩⟩
  · exact ⟨Finset.mem_image.mpr ⟨_,hb,h₂⟩, Finset.mem_image.mpr ⟨_,ha,h₁⟩⟩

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
    tilt D (σ ∘ θ) = tilt (push h D) σ := by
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
    factor ν D (σ ∘ θ) = factor ν (push h D) σ := by
  have he := integral_map hm.aemeasurable (continuous_tilt D).aestronglyMeasurable
  rw [hm.map_eq] at he
  simp only [tilt_push h hi] at he
  rw [factor, factor, he, tilt_push h hi]

theorem shift_mapsBonds (a : Site) : MapsBonds (fun x => a + x) := by
  intro e
  exact ⟨(a + e.1, e.2), Or.inl ⟨rfl, (add_assoc _ _ _).symm⟩⟩

theorem factor_translate (hν : IsFreeBoundaryState betaChi ν)
    (a : Site) (D : Finset LatticeBond) (σ : SpinConfiguration 2) :
    factor ν D (QFTInfra.Lattice.MaximalCorrelation.translate a σ) =
      factor ν (push (shift_mapsBonds a) D) σ :=
  factor_push (shift_mapsBonds a) (add_right_injective a)
    ((NonGaussian.Threshold.state_of_free hν).stationary a) D σ

theorem factor_reflect (hν : IsFreeBoundaryState betaChi ν)
    (i : Fin 3) (k : ℤ) (D : Finset LatticeBond) (σ : SpinConfiguration 2) :
    factor ν D (σ ∘ axisReflection i k) =
      factor ν (push (axisReflection_mapsBonds i k) D) σ := by
  have hc : Critical.HasCubicSymmetry ν := (NonGaussian.Threshold.reflected hν).1.cubic
  have hinv : Function.Involutive (axisReflection i k) := by
    intro x
    funext j
    by_cases h : j = i <;> simp [axisReflection, h]
  exact factor_push (θ := axisReflection i k) (axisReflection_mapsBonds i k) hinv.injective
    (hc.axis (NonGaussian.Threshold.state_of_free hν).stationary i k) D σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door
end
