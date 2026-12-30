module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Fraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! A wider mesh window and a fixed displacement keep both dipole legs inside the punctured ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {W : Ultrafilter ℕ} {l : ℕ → Observable → ℝ} {x y : Magnetic r.K Δ}


open Infrared.Moving (scaledMesh scaledUnit)

/-- View the same lattice using a width enlarged by a fixed factor. -/
def wide : Scale S Q Δ where
  raw := m.raw
  hs := m.hs
  b := m.b
  a := scaledMesh ⟨64,by norm_num⟩ ∘ m.a
  z := scaledUnit Δ ⟨64,by norm_num⟩ ∘ m.z
  u := fun i => 64*m.u i
  pos i := Nat.mul_pos (by decide) (m.pos i)
  realized := Infrared.Moving.scale m.realized m.raw m.hs ⟨64,by norm_num⟩
  width := m.width.congr fun i => by
    simp only [Function.comp_apply,scaledMesh,Nat.cast_mul,Nat.cast_ofNat]
    ring

theorem wide_unit (i : ℕ) :
    m.wide.unit r i = (64:ℝ)^Δ * m.unit r i := mul_left_comm _ _ _

def offset (i : ℕ) : Site := Pi.single 0 ((16*m.u i:ℕ):ℤ)

theorem offset_norm (i : ℕ) : ‖m.offset i‖ = 16 * (m.u i:ℝ) := by
  simp [offset,Pi.norm_single,Int.norm_eq_abs]

theorem offset_box (i : ℕ) : m.offset i ∈ box (16*m.u i) := by
  rw [mem_box_norm,offset_norm,Nat.cast_mul,Nat.cast_ofNat]

def localize (i : ℕ) (x : Site) := m.wide.atSite i (x-m.offset i)

theorem localize_range (i : ℕ) {x : Site} (hx : x ∈ box (12*m.u i)) :
    ‖m.localize i x‖ ∈ Set.Icc (1/16:ℝ) (7/16) := by
  have ht : (0:ℝ) < m.wide.u i := Nat.cast_pos.mpr (m.wide.pos _)
  rw [localize,atSite_norm,Set.mem_Icc,le_inv_mul_iff₀ ht,inv_mul_le_iff₀ ht]
  have h₀ := norm_sub_le x (m.offset i)
  have h₁ := norm_le_norm_sub_add (m.offset i) x
  rw [norm_sub_rev] at h₁
  rw [offset_norm] at h₀ h₁
  have he : (m.wide.u i:ℝ) = 64 * m.u i := by simp [wide]
  have hx' := mem_box_norm.mp hx
  push_cast at hx'
  rw [he]
  constructor <;> linarith only [h₀,h₁,hx']

theorem localize_gap (i : ℕ) {x y : Site} {δ : ℝ} (hg : δ * m.u i ≤ ‖x-y‖) :
    δ/64 ≤ ‖m.localize i x - m.localize i y‖ := by
  have ht : (0:ℝ) < m.wide.u i := Nat.cast_pos.mpr (m.wide.pos _)
  rw [localize,localize,← atSite_sub,sub_sub_sub_cancel_right,atSite_norm,le_inv_mul_iff₀ ht]
  have he : (m.wide.u i:ℝ) = 64 * m.u i := by simp [wide]
  rw [he]
  linarith only [hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
end
