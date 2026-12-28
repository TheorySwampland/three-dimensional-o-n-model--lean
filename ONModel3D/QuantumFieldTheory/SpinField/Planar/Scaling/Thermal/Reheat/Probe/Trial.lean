module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Reconstruct
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Cutoff

/-! Original lattice inputs to the two-dipole channel. The radial tests
supply the reflected coefficient and common remainder mass. The same
finite angular determinants then provide the scale comparison and the
shrinking insertion on the selected realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Infrared (Dipole Row)
open Infrared.Mode (Reflection Rank)
open Reconstruction.Spectral (Inequalities)
open scoped Topology

def Laws (S : LatticeFamily) (P : FieldLaw 2) (η : ℝ) : Prop :=
  ∃ ε > (0:ℝ), ∀ Y ∈ Infrared.cluster P (profile P), Y ∈ family S ∧
    Scales Y (axisDimension Y) ∧ 1/2 + ε ≤ axisDimension Y ∧ axisDimension Y + ε ≤ 3/4 ∧
    Strict (profile Y) η ∧ Conformal (componentKernel Y) (axisDimension Y)

/-- The observations on the chosen dipoles use the original mesh laws.
The cell energies enter the dyadic spectral and determinant tests only. -/
def Trial (S : LatticeFamily) (L : ℕ → Row) (P : FieldLaw 2) (η : ℝ)
    (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) : Prop :=
  Laws S P η →
  ∃ (H A : Dipole) (E : FieldLaw 2 → ℝ) (α γ D B : ℝ),
    Geometry H A ∧ LowerSemicontinuousOn E (Infrared.cluster P (profile P)) ∧
    0 < α ∧ 0 < γ ∧ 0 < D ∧ 0 ≤ B ∧
    (∀ Y ∈ Infrared.cluster P (profile P),
      Inequalities T q u hu P Y (E Y) ∧
      Reconstruction.Moment.Probe S T q u hu P Y H A (axisDimension Y) (E Y) α D) ∧
    Reflection L (profile P) H A B ∧ Rank L P (profile P) E H A γ

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2} {η c C : ℝ}

theorem Trial.probes (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 < q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c)
    (ht : Trial S (h.lattice hS) P η T q u h.pos) :
    ProbeTests S (h.lattice hS) P η T q u h.pos := by
  intro _ hh
  obtain ⟨K,hK,hk⟩ := Infrared.Arm.cutoff_of_axis Current.bounded_twist hS h hT hq.le hz hl ho hg hc
  obtain ⟨H,A,E,α,γ,D,B,he,hE,hα,hγ,hD,hB,hp,hr,hm⟩ := ht hh
  obtain ⟨_,_,hy⟩ := hh
  have hsc (Y) (hY : Y ∈ Infrared.cluster P (profile P)) : ∃ Δ, Scales Y Δ :=
    ⟨_,(hy Y hY).2.1⟩
  have hd (Y) (hY : Y ∈ Infrared.cluster P (profile P)) (Δ : ℝ) (hΔ : Scales Y Δ) :
      ∃ a > (0:ℝ), Infrared.Radial Y H A Δ (E Y) α a 1 D := by
    have hv := (Reconstruction.Moment.probe_iff hS h hT hq.le hz hl ho hg hc hY hα).mp
      (hp Y hY).2
    rw [ho.axisDimension_eq hY hΔ] at hv
    exact ⟨_,hv.1,Reconstruction.Moment.radial_iff.mp hv.2⟩
  have hw : Infrared.Mirror.Expansion P (profile P) E H A α D := by
    intro Y hY Δ hΔ
    obtain ⟨a,_,ha⟩ := hd Y hY Δ hΔ
    exact ⟨a,1,ha⟩
  obtain ⟨J,hJ,M,hM,hc'⟩ := Infrared.Magnify.ready Current.bounded_twist h hS hT hq
  obtain ⟨U,_,hu⟩ := h.initial hS hT hq he.inner he.inside ho
  refine ⟨H,A,E,α,γ,D,he,hE,hα,hγ,hD,hp,?_,?_⟩
  · exact Infrared.Mirror.comparison h.heated ho hsc he.inside hα hD.le hw hB hr.positive
      hK hk hJ hM hc' hu
  exact Infrared.Mode.reconstruct h.heated ho he.inside he.distant.outside hα hγ hd
    hB hr hm hK hk hJ hM hc'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe
end
