module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Anchor

/-! The odd reading of a probe reduces to the first descendant
along the chosen coordinate. All other coordinates are removed
by the two commuting half-turns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step pole
open Stress.Fusion.Odd hiding site
open Dose.Leg
open Dose.Leg.Insert (site site_ne site_inside site_radius buffer prepare)
open Dose.Neutral.Dipole (base Profile)
open Dose.Neutral.Angular (step)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ d e c t : ℝ}
    {i j k : Fin 3} {x y z : Magnetic K Δ}


structure Line (K : Kernel 2) (Δ : ℝ) (i : Fin 3) where
  geometry : Geometry K Δ
  pos : 0 < Δ
  center : realSpan K Δ ≤ sector Δ (Magnet.state K Δ 0)
  v : Magnetic K Δ
  belongs : v ∈ axial K Δ i
  eigen : Eigen (magneticExtension K) Δ (Δ+1) v
  unit : ⟪v,v⟫_ℝ = 1
  leading : axial K Δ i ≤ sector (Δ+1) v

variable (L : Line K Δ i)

theorem in_sector {p : ℝ} (hx : x ∈ sector p y)
    (hz : z ∈ Band (magneticExtension K) Δ p) :
    ⟪z,x⟫_ℝ = ⟪x,y⟫_ℝ * ⟪z,y⟫_ℝ := by
  have hh := hx z hz
  rwa [inner_sub_right,real_inner_smul_right,sub_eq_zero] at hh

def Signed (K : Kernel 2) (Δ : ℝ) (i : Fin 3) (z : Magnetic K Δ) : Prop :=
  ∀ j, i ≠ j → flip K Δ j z = -z

theorem same_deviation (h : Geometry K Δ) (hj : i ≠ j) (hz : Signed K Δ i z)
    (x : Magnetic K Δ) : ⟪z,deviation j x⟫_ℝ = ⟪z,x⟫_ℝ := by
  have h₁ := h.flip_inner j z x
  rw [hz _ hj,inner_neg_left] at h₁
  rw [deviation,real_inner_smul_right,inner_sub_right]
  linarith only [h₁]

theorem Line.coordinate (hz : Signed K Δ i z)
    (hb : z ∈ Band (magneticExtension K) Δ (Δ+1)) (hx : x ∈ realSpan K Δ) :
    ⟪z,x⟫_ℝ = ⟪x,L.v⟫_ℝ * ⟪z,L.v⟫_ℝ := by
  let j := (pair i).1
  let k := (pair i).2
  have hij : i ≠ j := (pair_ne i).1
  have hik : i ≠ k := (pair_ne i).2
  have hjk : j ≠ k := (pair_lt i).ne
  have h := L.geometry
  have h₁ := (h.split hij.symm hjk hik (h.deviation_mem hx j) (h.odd j x)).1
  have h₂ : Signed K Δ i L.v := fun _ hh => axial_flip L.belongs hh
  have ht := in_sector (L.leading h₁) hb
  rw [same_deviation h hik hz,same_deviation h hij hz,
    real_inner_comm L.v,same_deviation h hik h₂,same_deviation h hij h₂] at ht
  exact ht.trans (congrArg (· * ⟪z,L.v⟫_ℝ) (real_inner_comm ..))

theorem point_deviation (h : Geometry K Δ) (hij : i ≠ j) :
    deviation j (pole K Δ (site i)) ∈ axial K Δ i := by
  let P := pole K Δ (site i)
  let Q := pole K Δ (-site i)
  have he (k : Fin 3) (hk : i ≠ k) : flip K Δ k P = Q := by
    unfold P Q
    rw [Insert.flip_site h,ite_eq_right hk.symm]
  have hp := pole_real (K := K) (Δ := Δ) (site_ne i) (site_inside i)
  have ha (k : Fin 3) (hk : i ≠ k) :
      flip K Δ k (deviation j P) = -deviation j P := by
    have ht := h.flip_twice k P
    rw [he _ hk] at ht
    rw [deviation,map_smul,map_sub,he _ hij,he _ hk,ht]
    module
  exact mem_axial (pair_ne i).1 (pair_ne i).2 (pair_lt i).ne (h.deviation_mem hp j)
    (ha _ (pair_ne i).1) (ha _ (pair_ne i).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
