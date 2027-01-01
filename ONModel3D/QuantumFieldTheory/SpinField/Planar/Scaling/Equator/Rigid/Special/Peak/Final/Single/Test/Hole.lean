module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Real.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Pressure.Marked
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Outside a scalar aperture the sensor cell misses the primitive guard. Inside the aperture its scalar coefficient is exactly zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one cut_zero)
open Source
open Source.Representation.Wall (width δ μ span)
variable {s : Schedule F.ν B} {n m k : ℕ} {E J η : ℝ}
open Pressure (Small Power)
open Source.Expansion (affine_blank)
variable {θ : ℝ}

def guardPrice (s : Schedule ν B) (u : ℝ) := 64^4 * s.C * u^(-(4:ℝ))

structure Guard (F : Frame) (u a L : ℝ) (b : Hole) : Prop where
  fits : F.Fits b u
  center : b.x = 0
  value : b.value = F.A
  price : b.charge ≤ L * a
  disjoint : ∀ y, u ≤ ‖y‖ → Disjoint (cell F y) b.guard

private theorem guard_disjoint (h : Points F P C) (hu : 2*P.U*F.ρ ≤ u)
    {b : Hole} (hc : b.x = 0) (hn : b.n = Count.inner (exp F.t) u)
    (y : Point 2) (hy : u ≤ ‖y‖) : Disjoint (cell F y) b.guard := by
  have hr := h.ready.smooth
  have hp := mul_le_mul_of_nonneg_right P.spin.size hr.le
  have hv := h.ready.positive.trans_le hu
  have ht := exp_pos F.t
  have he := Nat.floor_le (show 0 ≤ u/64*exp F.t by positivity)
  have hd := Nat.ceil_lt_add_one (show 0 ≤ 4*F.ρ*exp F.t by positivity)
  refine Finset.disjoint_left.mpr fun z hz hz' => ?_
  have h₁ := (F.moved_iff (siteAt F y) z (Gradient.radius F)).mp hz
  have h₂ := (F.moved_iff b.x z (8*b.n)).mp hz'
  rw [hc,Frame.position_zero,dist_zero_right,hn,Count.inner] at h₂
  unfold Gradient.radius at h₁
  push_cast at h₂
  have h₃ := norm_le_norm_sub_add y (F.position (siteAt F y))
  have h₄ := norm_le_norm_sub_add (F.position (siteAt F y)) (F.position z)
  rw [norm_sub_rev,← dist_eq_norm] at h₄
  have hi := mul_le_mul_of_nonneg_right (show u ≤ F.ρ +
      (dist (F.position z) (F.position (siteAt F y)) + ‖F.position z‖)
    by linarith only [hy,h₃,h₄,h.offset y]) ht.le
  linarith only [he,hd,h₁,h₂,h.ready.large,hi,
    mul_le_mul_of_nonneg_right hu ht.le,mul_le_mul_of_nonneg_right hp ht.le]

theorem Station.guard (h : Station F s n m k a q t l u C J E) :
    ∃ b, Guard F u a (guardPrice s u) b := by
  have ht := h.slice.chain s.T u ⟨h.lower,by linarith only [h.thin]⟩ u
    ⟨le_rfl,by linarith only [h.pos]⟩
  have hc := h.ready.segment le_rfl le_rfl h.ready.small
  obtain ⟨_,hf⟩ := hc.fits le_rfl 0 ht.prepared.scalar.bounded ht.prepared.inner_scalar
  refine ⟨_,hf,rfl,?_,?_,guard_disjoint h.sensor h.room_left rfl rfl⟩
  · exact shift_zero _
  change prediction F.A (Count.inner (exp F.t) u) ≤ _
  have cp := h.slice.chain s.T (1*u) ⟨by simpa using h.lower,
    by rw [one_mul]; linarith only [h.thin]⟩ (1*u)
      ⟨le_rfl,by rw [one_mul]; linarith only [h.pos]⟩
  have hb := cp.scalar_bound (r := u) ⟨h.pos,by linarith only [h.thin]⟩
    (show (1:ℝ) ∈ Ioc 0 1 from ⟨one_pos,le_rfl⟩) h.slice.power
  simpa only [guardPrice,one_mul,one_rpow,mul_one,show -(3+1:ℝ) = -4 by norm_num,
    mul_right_comm (64^4*s.C) a] using hb.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
