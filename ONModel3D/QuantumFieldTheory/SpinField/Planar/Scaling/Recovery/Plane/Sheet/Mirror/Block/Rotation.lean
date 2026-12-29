module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Formula

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror

open Filter MeasureTheory Set
open StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (level lower upper mirror reindex)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge
open Scaling.Equator.Loop.Time
open scoped ComplexConjugate ComplexInnerProductSpace

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

/-- A finite family of rotations changing the specified row of digits
and preserving every remaining digit on that event. -/
structure Gate (x y : Row s) where
  rot : Site → Rot 2
  sends : ∀ {t : Finset Bit}, Disjoint s t → ∀ z : Row t, ∀ σ : Config,
    turn (area s) rot σ ∈ hit y ∩ hit z ↔ σ ∈ hit x ∩ hit z

def gate (x y : Row s) : Gate x y :=
  ⟨(Sends.all x y).choose,(Sends.all x y).choose_spec⟩

namespace Gate

variable {x y : Row s} (B : Gate x y)

def change : Config → Config := turn (area s) B.rot

def factor : Config → ℝ := sideFactor s B.rot

theorem continuous_change : Continuous B.change := continuous_turn _ _

theorem continuous_factor : Continuous B.factor := sideFactor_continuous _ _

theorem hit_change (σ : Config) : B.change σ ∈ hit y ↔ σ ∈ hit x := by
  let z : Row ∅ := fun _ => false
  have hz (τ : Config) : τ ∈ hit z := hit_iff.mpr fun i => (Finset.notMem_empty _ i.prop).elim
  exact ⟨fun h => ((B.sends (Finset.disjoint_empty_right s) z σ).mp ⟨h,hz _⟩).1,
    fun h => ((B.sends (Finset.disjoint_empty_right s) z σ).mpr ⟨h,hz _⟩).1⟩

theorem change_off (σ : Config) {i : Site} (h : i 0 ≠ 0) : B.change σ i = σ i := by
  have hi : i ∉ area s := fun he => h (area_plane s he)
  rw [change,turn,ite_eq_right hi]

theorem reflect_change (σ : Config) :
    reflection 0 0 (B.change σ) = B.change (reflection 0 0 σ) := by
  funext i
  by_cases hi : i 0 = 0
  · have hmir : mirror 0 0 i = i := Stiffness.Markov.mirror_level hi
    change B.change σ (mirror 0 0 i) = _
    rw [hmir,change,turn,turn]
    simp [reflection,reindex,hmir]
  · have h' : mirror 0 0 i 0 ≠ 0 := by rw [Stiffness.Markov.mirror_apply]; omega
    change B.change σ (mirror 0 0 i) = _
    rw [B.change_off _ h',B.change_off _ hi]
    rfl

theorem tilt (hν : IsFreeBoundaryState betaChi ν) {f : Config → ℂ} (hf : Measurable f) :
    (∫ σ, (pair B.factor σ : ℂ) * f (B.change σ) ∂ν.toMeasure) =
      ∫ σ, f σ ∂ν.toMeasure := by
  have he := map_turn_reweight (free_isGibbs hν) (area s) B.rot
  have hi := integral_map (μ := reweight ν.toMeasure (changeWeight betaChi (area s) B.rot))
    B.continuous_change.aemeasurable (f := f) hf.aestronglyMeasurable
  rw [change,he,reweight,integral_withDensity_eq_integral_toReal_smul
    (changeWeight betaChi (area s) B.rot).continuous.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) hi.symm
  dsimp only [factor]
  rw [sideFactor_pair,ENNReal.toReal_ofReal (changeWeight_pos ..).le,Complex.real_smul]
  rfl

end Gate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror
end
