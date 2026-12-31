module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Cancel
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Kernel

/-! The same scalar eigenvector sets both coefficients on every coordinate
axis. Its normalization is allowed to include the fixed change of radius
between the prediction unit and the magnetic leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction hiding radius
open Planar.Stress Planar.Stress.Geometry
open Planar.Stress.Insertion.Radial hiding pole
open Dose.Leg
open Dose.Leg.Insert (site site_inside site_ne prepare)
open Heated.Rigid.Axial (Line Signature)
open Dose.Neutral.Dipole (base)
open Filter QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ d : ℝ} (r : Bond.Radial Q Δ μ)
    (g : Geometry r.K Δ) (hw : NonGaussian.Pairing.WordBound Q)
    {x : Magnetic r.K Δ} (hx : Infrared.Wedge.DipoleLaw r.K Δ d x)

include g hw hx

theorem signature (i : Fin 3) :
    Signature i (prepare r.K Δ d i x) d ⟪x,base r.K Δ⟫_ℝ := by
  intro b t ht ht'
  have ha : UnitRadius t := ⟨ht,ht'.le.trans (by norm_num)⟩
  have hy : signed b (site i) ≠ 0 := by cases b <;> simp [signed,site_ne]
  have hy' : radius (signed b (site i)) < 1 := by
    cases b <;> simp [signed,radius_neg,site_inside]
  have hh : radius (t • signed b (site i)) < 1/4 := by
    rw [radius_smul ht.le]
    exact (mul_le_of_le_one_right ht.le hy'.le).trans_lt ht'
  rw [g.flow_pole hy hy' ha,Infrared.Wedge.amplitude r g hw hx i (smul_ne_zero ht.ne' hy) hh,
    Insert.polar i b ha]
  rfl

theorem inserted (hn : x ∈ Insert.neutral r.K Δ)
    (ho : OrthogonalLaw (Q.map (fun ω => r.unit.val • ω)))
    (hfull : Planar.Stress.Fusion.Odd.Full r.K Δ)
    (hf : FiniteDimensional ℝ (Band (magneticExtension r.K) Δ (Δ+1)))
    (i : Fin 3) (b : Bool) :
    remainder i (prepare r.K Δ d i x) d ⟪x,base r.K Δ⟫_ℝ b ∈
      (Band (magneticExtension r.K) Δ (degree Δ b))ᗮ := by
  have hs := Infrared.Wedge.Kernel.real_sector r ho g hfull
  have hl : 0 < Δ := by linarith only [r.lower]
  have hu : Δ < 1 := by linarith only [r.upper]
  obtain ⟨v,hv,he,huv,hs'⟩ := g.descendant hf hl hu hs i
  exact cancellation ⟨g,hl,hs,v,hv,he,huv,hs'⟩ hf hu (signature r g hw hx i)
    (Insert.real r g hw i d hn) (Infrared.Wedge.transverse r g hw hx (pair_ne i).2) b

omit hx
variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest}
    {y : Magnetic r.K Δ} (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hQ : Q ∈ Equator.Rigid.Special.primaryLaws ν S f)
    (hr : r.K = Equator.Rigid.normalizedKernel Q) (hΔ : Δ = Equator.Law.dimension f Q)
    (hy : Primary.Visible r d y)

include hν hS hf hQ hr hΔ hy
omit hw

theorem primary (a : ℝ) (i : Fin 3) (b : Bool) :
    remainder i (prepare r.K Δ d i (a • (‖y‖⁻¹ • y))) d (a*‖y‖) b ∈
      (Band (magneticExtension r.K) Δ (degree Δ b))ᗮ := by
  subst Δ
  obtain ⟨_,_,_,_,_,_,_,_,hu,hb⟩ := Primary.row hν hS hf hQ
  rw [← hr] at hu hb
  have ho := Infrared.Wedge.Kernel.scaled_orthogonal
    (Equator.Rigid.cluster_orthogonal hν hS hQ.1) r.unit.val
  obtain ⟨_,hn,_,_,_,hc,hx⟩ := hy.coupling g ho
  have hax : Infrared.Wedge.DipoleLaw r.K _ d (a • (‖y‖⁻¹ • y)) := by
    intro v w hv
    rw [real_inner_smul_left,hx hv,mul_left_comm,← real_inner_smul_left]
  have ht := inserted r g (Bond.cluster_wick hν hS hf hQ.1) hax
    ((Insert.neutral _ _).smul_mem _ hn) ho hu (hb _) i b
  rwa [real_inner_smul_left,hc] at ht

theorem radial_limit (a : ℝ) (i : Fin 3) (b : Bool) :
    Tendsto (fun t => normalized (magneticExtension r.K) Δ (degree Δ b) t
      (remainder i (prepare r.K Δ d i (a • (‖y‖⁻¹ • y))) d (a*‖y‖) b))
      (𝓝[>] 0) (𝓝 0) := by
  have he : 0 ≤ degree Δ b := by unfold degree; split <;> linarith only [r.lower]
  exact Planar.Stress.Fusion.Odd.Threshold.vanish g.conformal g.bounded he
    (primary r g hν hS hf hQ hr hΔ hy a i b)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector
end
