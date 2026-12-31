module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Sensor.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Exchange
import Mathlib.Tactic.Linarith

/-! Choose the wall radius shared by the magnetic point and
each of the probes in the outer annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter Stress Stress.Fixed Stress.Fixed.Construction
open MeasureTheory QFTInfra.Foundation Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Response.Support (patch mem_patch)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : Grid.Law} {n : ℕ} {h : ℝ} {x : Point 2}

open Selection.Network.Eliminate.Origin.Cap.Law (half_floor)
open scoped Topology

def inner (n : ℕ) := ⌊(1/256:ℝ)*n⌋₊

def tiny (n : ℕ) := ⌊(1/8192:ℝ)*n⌋₊

theorem tiny_tends : Tendsto tiny atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 1/8192))

structure Room (n : ℕ) : Prop where
  positive : 1 ≤ tiny n
  ratio : (n:ℝ) ≤ 16384*(tiny n:ℝ)
  fits : 16*tiny n ≤ inner n
  inner_le : 256*inner n ≤ n
  cover : 3*n ≤ 2048*inner n

theorem room : ∀ᶠ n in atTop, Room n := by
  filter_upwards [half_floor (by norm_num : (0:ℝ) < 1/256),
    half_floor (by norm_num : (0:ℝ) < 1/8192),tiny_tends.eventually_ge_atTop 1] with n hi ht hn
  have a : (tiny n:ℝ) ≤ (1/8192:ℝ)*n := Nat.floor_le (by positivity)
  have b : (inner n:ℝ) ≤ (1/256:ℝ)*n := Nat.floor_le (by positivity)
  have c : (1/256:ℝ)*n/2 ≤ inner n := hi.2
  have d : (1/8192:ℝ)*n/2 ≤ tiny n := ht.2
  exact ⟨hn,by linarith,by exact_mod_cast (show 16*(tiny n:ℝ) ≤ inner n by linarith),
    by exact_mod_cast (show 256*(inner n:ℝ) ≤ n by linarith),
    by exact_mod_cast (show 3*(n:ℝ) ≤ 2048*inner n by linarith)⟩

theorem Room.inner_pos (hr : Room n) : 1 ≤ inner n := by
  have := hr.positive
  have := hr.fits
  omega

theorem Room.outer (hr : Room n) {r : ℕ} (hw : 16*n ≤ r) : 4096*inner n ≤ r := by
  have := hr.inner_le
  omega

theorem Room.annulus (hr : Room n) {R : Finset Site} (hR : R ⊆ box (3*n))
    (h : ∀ a ∈ R, (n:ℝ)/2 ≤ ‖a‖) : R ⊆ Count.annulus (inner n) := by
  intro a ha
  have hp : (0:ℝ) < inner n := Nat.cast_pos.mpr hr.inner_pos
  have hi : 256*(inner n:ℝ) ≤ n := by exact_mod_cast hr.inner_le
  exact Count.mem_annulus.mpr ⟨(Cut.box_subset hr.cover) (hR ha),by linarith [h a ha]⟩

theorem Room.inside (hr : Room n) (hu : h ≤ 1/131072) (hx : ‖x‖ ≤ 1/16384) :
    patch (mesh n) x (8*h) ⊆ box (3*tiny n) := by
  have hn : 0 < n := by have := hr.inner_le; have := hr.inner_pos; omega
  have ht : ⌈(‖x‖ + 8*h) / (mesh n).val⌉₊ ≤ 3*tiny n := by
    rw [Nat.ceil_le,mesh_val hn,div_inv_eq_mul]
    push_cast
    linarith only [hr.ratio,mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n),Nat.cast_nonneg (α := ℝ) (tiny n)]
  intro a ha
  exact Cut.box_subset ht (Finset.mem_filter.mp ha).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
