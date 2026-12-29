module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Source.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Dimension

/-! The absolute constant of a conformal cluster is the finite part of
its spherical free energy. The scaling dimension is determined by the
law, so the constant is a function of the law alone. The caps on a
latitude have the hemisphere energy at the rescaled source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction MeasureTheory Set Filter Real
open NonGaussian (betaChi)
open Rigid.Special (primaryLaws)
open Peak.Curvature (HasPart)
open Sphere (profile freeEnergy calibrate smooth_freeEnergy)
open Loop (Weight Expansion patch)
open Loop.Source (hemisphere strength)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {Δ f g : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

/-- A number is the spherical constant of the law. -/
def Part (P : FieldLaw 2) (f : ℝ) : Prop :=
  ∃ (hP : P ∈ clusterLaws ν S p) (Δ : ℝ) (hs : Scales P Δ),
    Conformal (Magnetic.kernel P) Δ ∧ HasPart (profile (freeEnergy hν hS hp hP hs) (3-Δ)) f

theorem Part.unique (h : Part hν hS hp P f) (h' : Part hν hS hp P g) : f = g := by
  obtain ⟨hP,Δ,hs,_,hf⟩ := h
  obtain ⟨_,Γ,ht,_,hg⟩ := h'
  obtain rfl : Δ = Γ := (Law.dimension_eq hν hS hp hP hs).symm.trans
    (Law.dimension_eq hν hS hp hP ht)
  exact hf.unique hg

open Classical in
/-- The spherical constant, with value zero away from conformal clusters. -/
def part (P : FieldLaw 2) : ℝ :=
  if h : ∃ f, Part hν hS hp P f then h.choose else 0

theorem Part.eq (h : Part hν hS hp P f) : part hν hS hp P = f := by
  have he : ∃ f, Part hν hS hp P f := ⟨f,h⟩
  rw [part,dite_eq_left he]
  exact he.choose_spec.unique hν hS hp h

/-- Excess of the cap of radius r at source strength T, read on the
hemisphere at the strength carried by the conformal map of the cap. -/
def cap (hP : P ∈ clusterLaws ν S p) (hs : Scales P Δ) (T r : ℝ) : ℝ :=
  hemisphere (1/(3-Δ)) (freeEnergy hν hS hp hP hs) (strength (1/(3-Δ)) T r)

theorem cap_continuous (hP : P ∈ clusterLaws ν S p) (hs : Scales P Δ) (T : ℝ) :
    ContinuousOn (cap hν hS hp hP hs T) (Icc (2/5) (11/5)) := by
  have hF := smooth_freeEnergy hν hS hp hP hs
  have hc : ContinuousOn (strength (1/(3-Δ)) T) (Icc (2/5) (11/5)) := by
    unfold strength
    exact continuousOn_const.mul (continuous_sin.continuousOn.rpow_const fun r hr =>
      Or.inl (Loop.Source.sin_pos hr).ne')
  have hh : Continuous (hemisphere (1/(3-Δ)) (freeEnergy hν hS hp hP hs)) := by
    unfold hemisphere
    exact hF.continuous.sub ((continuous_id.mul (hF.continuous_deriv le_rfl)).div_const _)
  exact hh.comp_continuousOn hc

/-- Existence of the constant, and the strong source expansion of all
three caps used by a latitude test with this same constant. -/
theorem expansion (hP : P ∈ clusterLaws ν S p) (hs : Scales P Δ)
    (hc : Conformal (Magnetic.kernel P) Δ) :
    Part hν hS hp P (part hν hS hp P) ∧
      ∀ {η : ℝ × ℝ → ℝ}, Weight η → tsupport η ⊆ patch →
        Expansion η (cap hν hS hp hP hs) (part hν hS hp P) := by
  have hd : 0 < 3-Δ := by linarith only [(calibrate hν hS hp hP hs).1.2]
  obtain ⟨a,b,A,f,hA,_,hf,he⟩ := Sphere.Barrier.finite_part hν hS hp hP hs hc
  have h : Part hν hS hp P f := ⟨hP,Δ,hs,hc,hf⟩
  rw [h.eq hν hS hp]
  refine ⟨h,fun hw hp' => ?_⟩
  refine Loop.Source.cap (ε := fun _ => 0) (one_div_pos.mpr hd)
    (show 0 ≤ 4/3*(2*π^2*(3-Δ)*A) by positivity) he tendsto_const_nhds
    (.of_forall fun T => ⟨cap_continuous hν hS hp hP hs T,fun r _ => ?_⟩) hw hp'
  simp [cap]

theorem part_spec (h : P ∈ primaryLaws ν S p) : Part hν hS hp P (part hν hS hp P) := by
  obtain ⟨hP,Δ,hs,hc⟩ := h
  exact (expansion hν hS hp hP hs hc).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
end
