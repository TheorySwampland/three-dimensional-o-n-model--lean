module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Spatial.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Reflection.Correlation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Mixed

/-! A finite cylinder on the initial plane gives the same two-direction correlation as the powers of the time and space translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Light.Plane (Whole forward atom atom_ae)
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config area hit agree measurable_hit)
open Stress.Fixed.Gap.Report (Test)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {s : Finset Bit}

theorem bulk_pair {x : Whole ν} {F : Config → ℝ}
    (hx : ⇑x.val =ᵐ[ν.toMeasure] fun σ => (F σ : ℂ)) (b : Site) :
    ⟪x.val,bulkTranslate hν b x.val⟫ =
      ((∫ σ, F σ * F (shift b σ) ∂ν.toMeasure : ℝ) : ℂ) := by
  have ht := Thermal.Bond.shift_preserves hν b
  have he := (bulkTranslate_ae hν b x.val).trans (ht.quasiMeasurePreserving.ae_eq_comp hx)
  rw [L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hx,he] with σ h₁ h₂
  rw [h₁,h₂,Function.comp_apply,RCLike.inner_apply',Complex.conj_ofReal,Complex.ofReal_mul]

def realAtom (x : Row s) := (hit x).indicator (fun _ => (1:ℝ))

theorem realAtom_test (x : Row s) : Test (realAtom x) 1 := by
  refine ⟨measurable_const.indicator (measurable_hit x), fun σ => ?_⟩
  by_cases hs : σ ∈ hit x <;> simp [realAtom,hs]

theorem realAtom_depends (x : Row s) : DependsOn (realAtom x) (area s : Set Site) := by
  intro σ τ h
  have he := agree (fun i hi => h i hi) x
  by_cases hs : σ ∈ hit x
  · simp [realAtom,hs,he.mp hs]
  · simp [realAtom,hs,mt he.mpr hs]

theorem realAtom_ae (ν : ProbabilityMeasure Config) (x : Row s) :
    ⇑(atom ν x).val =ᵐ[ν.toMeasure] fun σ => (realAtom x σ : ℂ) := by
  refine (atom_ae ν x).trans (.of_forall fun σ => ?_)
  by_cases hs : σ ∈ hit x <;> simp [realAtom,hs]

theorem moments_atom (i : Fin 2) (L m : ℕ) (x : Row s) :
    moments (forward hν) (U hν i) L m (atom ν x) = correlation ν (realAtom x) i L m := by
  funext p q
  rw [moments_offset,bulk_pair hν (realAtom_ae ν x),Complex.ofReal_re]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
