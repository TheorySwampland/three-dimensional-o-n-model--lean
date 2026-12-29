module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint.Column

/-! A rank-two determinant of prepared spin readings is the
pairing against a single buffered derivative. All scalar factors are
positive and independent of the endpoints. -/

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

open Dose.Leg.Insert (unit_pos)
open Wedge (matrix legs)

def endpoint (x y : Magnetic K Δ) : Option Bool → Magnetic K Δ
  | none => vacuum K Δ
  | some false => x
  | some true => y

def scale (Δ d e : ℝ) : Option Bool → ℝ
  | none => (1/2:ℝ)^Δ
  | some false => unit Δ d
  | some true => unit Δ e

def weight (Δ d e : ℝ) := (unit Δ d * unit Δ e * ((1/2:ℝ)^Δ)^2)⁻¹

theorem weight_pos (Δ d e : ℝ) : 0 < weight Δ d e :=
  inv_pos.mpr (mul_pos (mul_pos (unit_pos Δ d) (unit_pos Δ e)) (by positivity))

def tangent (i : Fin 3) (d e : ℝ) (k : ℕ) (b : Bool) (y : Magnetic K Δ) :=
  weight Δ d e • derivative (vacuum K Δ) (column K Δ i k b) y

variable (r : Bond.Radial Q Δ μ) (h : Dose.Leg.Geometry r.K Δ) (hw : WordBound Q)
    (i : Fin 3) (d e : ℝ) (k : ℕ) (b : Bool) (x y : Magnetic r.K Δ)
include h hw

theorem prepared (v : Option Bool) :
    field r.K Δ i (endpoint x y v) = scale Δ d e v • legs i d e x y v := by
  rcases v with _|(_|_)
  · exact action_empty r h hw _
  · rw [endpoint,scale,legs,prepare,smul_inv_smul₀ (unit_pos Δ d).ne']
    rfl
  · rw [endpoint,scale,legs,prepare,smul_inv_smul₀ (unit_pos Δ e).ne']
    rfl

theorem entry (v w : Option Bool) :
    ⟪endpoint x y v,column r.K Δ i k b (endpoint x y w)⟫_ℝ =
      scale Δ d e v * (scale Δ d e w * matrix i (legs i d e x y) k b v w) := by
  rw [column_inner r h hw,prepared r h hw i d e,prepared r h hw i d e,map_smul,
    real_inner_smul_left,real_inner_smul_right]
  cases b <;> rfl

theorem value :
    ⟪x,tangent i d e k b y⟫_ℝ = wedge (matrix i (legs i d e x y) k b) false true := by
  have ht := entry r h hw i d e k b x y
  have h₁ := ht (some false) (some true)
  have h₂ := ht none none
  have h₃ := ht (some false) none
  have h₄ := ht none (some true)
  simp only [endpoint,scale] at h₁ h₂ h₃ h₄
  rw [tangent,real_inner_smul_right,reading,h₁,h₂,h₃,h₄,weight,wedge]
  have hp : unit Δ d * unit Δ e * ((1/2:ℝ)^Δ)^2 ≠ 0 :=
    (inv_pos.mp (weight_pos Δ d e)).ne'
  apply mul_left_cancel₀ hp
  rw [mul_inv_cancel_left₀ hp]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint
end
