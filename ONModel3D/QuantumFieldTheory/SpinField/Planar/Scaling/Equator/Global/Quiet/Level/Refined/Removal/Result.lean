module

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Residual.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Removal.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Power decay of the signed four-corner charge on actual
source vectors and all dyadic placements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Removal

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Selection.Speed (spacing)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}

theorem model (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => Residual.Model G ξ) := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  have hC := Corner.circles hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hf := (Rigid.Special.Interior.system hν hS hp hP hd hc).covariance
  have href := Disk.physical_reflections r hν hS ha hl hn hu hW ht he hp hd hf K hD hY hC
  have hΔ := prepare_dimension hν hS hp hP hd
  have h := Sphere.calibrate hν hS hp hP hd
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨ha',-⟩ := hg.calibrated hν hS hp hP hd
  obtain ⟨q,hq⟩ := select (by linarith only [ha',hg.gap] : 1/2 < Δ) hΔ.2
  filter_upwards [eventually_ge_atTop 1] with T hT l hL
  have hT₀ := zero_lt_one.trans_le hT
  have hupp := Upper.spherical (3-Δ) hT₀.le
  have hv := spherical_reads h.2.1 h.1 hT₀.le
  have hw := hv.exp_mem hΔ h.2.2 hupp hT₀
  have hb := Supply.physical r hν hS ha hl hn hu hW ht he hp hP K href.covers h.2.1 hΔ h.2.2 hT₀ (l*6)
  obtain ⟨C,B,h₁,h₂,h₃⟩ := exterior hΔ h.2.2 hq hupp hT₀ hL hb
    (x := Planar.Recovery.Plane.Embedding.j r hν hS ha hl hn hu
      (Loop.Time.Light.Plane.nested_le U hW) ht he (fieldSource hw))
    (fun {_ _ _} a he' h₀ h₁ {_} hY hy => Scaled.physical r hν hS ha hl hn hu hW ht he hp hP K href.covers
      hΔ h.2.2 (by positivity) hupp hT a he' hv hY h₀ h₁ hw hy)
  rw [spherical_source hν hS ha hl hn h.2.1 h.2.2 h.1 hw] at h₃
  exact ⟨C,B,q,h₁,h₂,hq.one,by linarith only [hq.low,hΔ.2],h₃⟩

theorem decays (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => Dyadic.Decays G ξ) :=
  Residual.actual hν hS hp (model hν hS hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Removal
