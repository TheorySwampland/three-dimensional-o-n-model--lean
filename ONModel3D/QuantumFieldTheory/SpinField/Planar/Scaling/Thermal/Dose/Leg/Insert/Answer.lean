module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Exchange

/-! The prepared leg has the scalar three-point response.
Its coefficient is the actual projection against the single
unit-separation trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial hiding step shrink
open Stress.Insertion.Radial.Buffer
open Stress.Geometry
open NonGaussian.Pairing
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Spectrum} {Δ : ℝ} {z : Point 2}

open NonGaussian (betaChi)
open Neutral.Dipole (base)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {e d : ℝ} {L : Bond.Line Q}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p)
    (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ) (hw : WordBound Q)
    (hd : L.Dimension e) (hu : L.Dominates μ)

theorem constant (Δ d p c : ℝ) (hp : 0 ≤ p) :
    (unit Δ d)⁻¹ * ((1/2:ℝ)^Δ * shrink^Δ * (((1/2:ℝ)*p)^(d-2*Δ) * c)) =
      c * p^(d-2*Δ) := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hp]
  apply mul_left_cancel₀ (unit_pos Δ d).ne'
  rw [mul_inv_cancel_left₀ (unit_pos Δ d).ne',unit]
  ring

include hν hS hp hQ h hw hd hu

theorem answer (i : Fin 3) {x : Magnetic r.K Δ} (hx : x ∈ neutral r.K Δ)
    (he : Eigen (magneticExtension r.K) Δ d x) (h₀ : 0 < d) (hl : d ≤ e)
    {y : Point 2} (hy : y ≠ 0) (hy' : radius y < 1/4) :
    ⟪prepare r.K Δ d i x,pole r.K Δ y⟫_ℝ =
      ⟪x,base r.K Δ⟫_ℝ * radius (axis i - (1/2:ℝ) • y)^(d-2*Δ) := by
  obtain ⟨v,w,hv,hv',hs,hg,ha,hb,hr⟩ := configuration i hy hy'
  have hh : Good (![v+w,-v+w] : Config 2 2) := by
    rwa [show (![v+w,-v+w] : Config 2 2) = Neutral.Dipole.shift ![v,-v] w by
      funext k; fin_cases k <;> rfl]
  have he' := Neutral.Dipole.component r h hw hd hu he hl hv hv' hs hg h₀
    (two_color hν hS hp hQ r h hx hh)
  rw [ha,hb,hr] at he'
  rw [single r h hw i d x hy (hy'.trans (by norm_num)),he']
  exact constant _ _ _ _ (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert
end
