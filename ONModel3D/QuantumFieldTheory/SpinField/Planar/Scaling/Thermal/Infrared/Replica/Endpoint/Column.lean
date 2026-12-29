module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Orbit

/-! The vacuum and both prepared endpoints use the same
one-spin operator. Its buffered product gives a single vector that
represents the entire derivative, before any spectral restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint

open Filter
open scoped Topology InnerProductSpace

open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress Stress.Geometry
open Stress.Insertion.Radial hiding step
open Stress.Insertion.Radial.Buffer (step mass shrink)
open Dose.Leg (Magnetic pole normalized flip)
open Dose.Leg.Insert (site site_radius action unit prepare buffer)
open Dose.Neutral (wedge)
open Dose.Neutral.Dipole (vacuum emptyWord)
open NonGaussian.Pairing (WordBound)
open Crossing (Spectrum)
variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Spectrum} {Δ d e : ℝ}
    {x y : Magnetic K Δ} {i : Fin 3} {k : ℕ} {b : Bool}

variable (r : Bond.Radial Q Δ μ) (h : Dose.Leg.Geometry r.K Δ) (hw : WordBound Q)

include h hw in
theorem action_empty (i : Fin 3) :
    action r.K Δ (site_radius i) (vacuum r.K Δ) =
      (1/2:ℝ)^Δ • pole r.K Δ (site i) := by
  rw [vacuum,Dose.Leg.Insert.action_word r h hw,mass,site_radius,
    energy,show emptyWord.length = 0 from rfl,pow_zero,mul_one,vector_eq_state]
  have hx : (Stress.Insertion.Radial.Buffer.step (site_radius i) 0 emptyWord).point =
      (fun _ : Fin 1 => site i) := by funext j; fin_cases j; rfl
  have hl : (Stress.Insertion.Radial.Buffer.step (site_radius i) 0 emptyWord).label =
      (fun _ : Fin 1 => (0 : Fin 2)) := by funext j; fin_cases j; rfl
  erw [hl,hx]
  rfl

def field (K : Kernel 2) (Δ : ℝ) (i : Fin 3) :=
  action K Δ (site_radius (Dose.Leg.pair i).1)

def middle (K : Kernel 2) (Δ : ℝ) (i : Fin 3) (k : ℕ) (b : Bool) :
    Magnetic K Δ →L[ℝ] Magnetic K Δ :=
  (normalized (magneticExtension K) Δ Δ (buffer k)).comp
    (if b then ContinuousLinearMap.id ℝ _ else flip K Δ i)

def column (K : Kernel 2) (Δ : ℝ) (i : Fin 3) (k : ℕ) (b : Bool) :
    Magnetic K Δ →L[ℝ] Magnetic K Δ :=
  (field K Δ i).comp ((middle K Δ i k b).comp (field K Δ i))

def derivative (Ω : Magnetic K Δ) (B : Magnetic K Δ →L[ℝ] Magnetic K Δ) (y : Magnetic K Δ) :=
  ⟪Ω,B Ω⟫_ℝ • B y - ⟪Ω,B y⟫_ℝ • B Ω

theorem reading (B : Magnetic K Δ →L[ℝ] Magnetic K Δ) (x y Ω : Magnetic K Δ) :
    ⟪x,derivative Ω B y⟫_ℝ =
      ⟪x,B y⟫_ℝ * ⟪Ω,B Ω⟫_ℝ - ⟪x,B Ω⟫_ℝ * ⟪Ω,B y⟫_ℝ := by
  rw [derivative,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  ring

include h hw in
theorem column_inner (i : Fin 3) (k : ℕ) (b : Bool) (x y : Magnetic r.K Δ) :
    ⟪x,column r.K Δ i k b y⟫_ℝ = ⟪field r.K Δ i x,
      middle r.K Δ i k b (field r.K Δ i y)⟫_ℝ := by
  change ⟪x,field r.K Δ i _⟫_ℝ = _
  rw [← ContinuousLinearMap.adjoint_inner_left,field,
    Dose.Leg.Insert.self_adjoint r h hw]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint
end
