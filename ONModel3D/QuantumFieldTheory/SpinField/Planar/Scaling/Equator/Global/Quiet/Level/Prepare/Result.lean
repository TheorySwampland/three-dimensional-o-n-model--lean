module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Inversion.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Spherical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Actual

/-! Exterior preparation of the normalized spherical source on every
physical grid. The stronger estimate keeps the source strength out
of the operator norm budget. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Selection.Speed (spacing)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

theorem prepares_source :
    OnSource hν hS hp P (fun G ξ _ Δ =>
      ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 0 < R →
        Prepares (planeNet G.net (Metric.ball 0 R)) G.vacuum (ξ T) (diskCost Δ R * T^4)) := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY T hT R hR
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  have hC := Corner.circles hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hf := (Rigid.Special.Interior.system hν hS hp hP hd hc).covariance
  have hΔ := prepare_dimension hν hS hp hP hd
  have h := Sphere.calibrate hν hS hp hP hd
  have hT₀ := zero_lt_one.trans_le hT
  have hupp := Upper.spherical (3-Δ) hT₀.le
  have hv := spherical_reads h.2.1 h.1 hT₀.le
  have hw := hv.exp_mem hΔ h.2.2 hupp hT₀
  have hm := physical_disk r hν hS ha hl hn hu hW ht he hp hP K
    (Disk.physical_reflections r hν hS ha hl hn hu hW ht he hp hd hf K hD hY hC).covers
    hΔ h.2.2 hupp hT hv hw hR
  rw [spherical_source hν hS ha hl hn h.2.1 h.2.2 h.1 hw] at hm
  exact hm

theorem prepared : OnSource hν hS hp P Prepared := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have hs := prepares_source hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  exact prepared_of_large_disk fun T hT R hR => ⟨R,_,le_rfl,hs T hT R hR⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
