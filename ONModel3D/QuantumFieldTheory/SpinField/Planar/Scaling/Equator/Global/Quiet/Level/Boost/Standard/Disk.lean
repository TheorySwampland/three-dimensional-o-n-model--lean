module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Standard.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Wedge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Great
public import UniqueCFT.Conformal.Modular.Limit.Base

/-! The unit hemisphere of the physical net is cyclic for every spherical source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Standard

open Complex Filter Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Perturb
open scoped Topology ComplexConjugate InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}

open Critical Critical.Interaction NonGaussian MeasureTheory
open Equator.Loop.Time
open Light.Plane (nested_le)
open Selection.Speed (spacing)
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open UniqueCFT.Entropy.Pulse (planeNet)
open Sphere (half half_laplace free state prepared)
open NormedSpace (normalize)
open Real (exp exp_pos)

variable {Q : FieldLaw 2} {c Δ : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))

include hr hΔ in
theorem whole (T : ℝ) :
    MemLp (fun w => Real.exp ((T • half hu : Lp ℝ 2 Q.toMeasure) w)) 2 Q.toMeasure :=
  (half_laplace hu hr hΔ T).ae_eq (((Lp.coeFn_smul T (half hu)).fun_comp Real.exp).symm)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a : ℕ → Spacing} {z : Spacing → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha hl hn in
omit [CompleteSpace H] in
theorem normalized (J : space Q →ₗᵢ[ℂ] H) (T : ℝ) :
    J (expVector (whole hu hr hΔ T)) ≠ 0 ∧
      normalize (J (expVector (whole hu hr hΔ T))) = J (state hu hr hΔ T) := by
  have hp : expVector (whole hu hr hΔ T) = prepared hu hr hΔ T := by
    rw [expVector,prepared]
    refine congrArg (Planar.Recovery.Plane.project Q) (Lp.ext ?_)
    filter_upwards [lift_ae (whole hu hr hΔ T),Sphere.wave_ae hu hr hΔ T,
      Lp.coeFn_smul T (half hu)] with w hw hw' hw''
    rw [hw,hw',hw'']
    rfl
  rw [hp]
  have he : ‖J (prepared hu hr hΔ T)‖ = Real.exp (free hu T / 2) := by
    rw [J.norm_map,Sphere.norm_prepared hu hr hΔ hν hS ha hl hn T]
  exact ⟨norm_ne_zero_iff.mp (he.trans_ne (exp_pos _).ne'),by
    rw [NormedSpace.normalize,he,state,map_smul,Complex.coe_smul,neg_div,Real.exp_neg]⟩

theorem disk {p : RealTest} {P : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => ∀ T,
      Cyclic (planeNet G.net (Metric.ball 0 2)) (ξ T)) := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY T
  obtain ⟨u,-,hu',he'⟩ := Disk.hemisphere hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  refine cyclic_conjugate ?_ (hu' T) he'
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  let L := j r hν hS ha hl hn hu (nested_le U hW) ht he
  have hj : L (Planar.Recovery.Plane.vacuum P) = G.vacuum :=
    j_vacuum r hν hS ha hl hn hu (nested_le U hW) ht he
  obtain ⟨_,_,hm,-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hP
  have hΔ := prepare_dimension hν hS hp hP hd
  have g := Sphere.calibrate hν hS hp hP hd
  obtain ⟨Y,Z,σ,hσ,hZ,hb,hx,hi⟩ := hemisphere_ray hν hS hp hP hm.1 g.2.1 g.2.2 hΔ
  have hact (n : ℕ) : RayAction (G.net.cut 0) L (Z n) :=
    RayReading.action r hν hS ha hl hn hu hW ht he hp hP K (hZ n)
      ((Hemisphere.window (3-Δ) n).flatTest_inside _ ⟨(half_pos Real.pi_pos).le,half_le_self Real.pi_pos.le⟩)
  obtain ⟨hz,hξ⟩ := normalized g.2.1 g.2.2 g.1 hν hS ha hl hn L T
  change Cyclic (G.net.cut 0) (L (state g.2.1 g.2.2 g.1 T))
  rw [← hξ]
  exact ray hj (angleReach r hν hS ha hl hn hu hW ht he hp hP) hact hσ hb hx hi T _ hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Standard
end
