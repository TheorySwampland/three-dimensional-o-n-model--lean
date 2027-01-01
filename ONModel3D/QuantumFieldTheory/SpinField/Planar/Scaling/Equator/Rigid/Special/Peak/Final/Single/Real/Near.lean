module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Real.Fixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At separated points use the true scalar. Closer points see the scalar only after deleting the local source. This split avoids a regularity assumption on the cutoff in its transition region. -/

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

theorem bulk_eq (F : Frame) (f : Point 2 → ℝ) (u : ℝ) :
    bulk F u 0 f = F.mask u 0 f F.A := by
  funext σ
  simp only [bulk,shift_zero,Frame.mask,Pi.mul_apply,Frame.weight,Frame.field,Pi.neg_apply,neg_mul,integral_neg]

theorem bulk_le (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : PositiveSource f B) (u : ℝ) (X : Observable) :
    |F.mean f (bulk F u 0 f * X)| ≤ |F.mean (F.blank u 0 f) (F.A*X)| := by
  have hm := hf.blank F u 0
  have hp := zero_lt_one.trans_le (Frame.mass_one hν hρ hm.toCompactSource hm.nonneg)
  have he := Frame.mass_mono hν hρ hm.toCompactSource hf.toCompactSource hm.nonneg
    (Frame.blank_le hf.nonneg _ _ _)
  change |Expansion.raw F f _ / F.mass f| ≤ |Expansion.raw F (F.blank u 0 f) _ / F.mass _|
  rw [bulk_eq,Expansion.remove_left hρ hf.toCompactSource,abs_div,abs_div,
    abs_of_pos hp,abs_of_pos (hp.trans_le he)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hp he

def restored (s : Schedule ν B) (C J E : ℝ) :=
  Cube.cost s C J E (Wall.restoring s)

def erased (s : Schedule ν B) (C J E : ℝ) :=
  Cube.cost s C J E (Cube.emptyFee s)


namespace Station

variable (h : Station F s n m k a q t l u C J E)
include h

theorem close (hf : PositiveSource f B) (hh : Regular s f)
    (hc : |F.correction 1 0 ω/a| ≤ s.D) (hx : ‖x‖ ∈ Icc u (span s.T)) :
    let r := ‖F.position (siteAt F x)‖
    ‖x‖ ≤ 2*r ∧
      ((4*u ≤ ‖x‖ ∧
        |F.mean f (F.insert u 0 f ω * F.point x)| ≤ restored s C J E * a * r^(-(3:ℝ))) ∨
       |F.mean f (bulk F u 0 f * F.point x)| ≤ erased s C J E * a * r^(-(3:ℝ))) := by
  intro r
  obtain ⟨hr,ht⟩ := h.mesh.locate hx
  have hd := h.sensor.offset x
  have he : |‖x‖ - r| ≤ F.ρ := (abs_norm_sub_norm_le ..).trans hd
  have hj : u/2 ≤ r := by linarith only [hx.1,ht]
  have hl := h.room.trans (mul_le_mul_of_nonneg_left hj (Wall.μ_mem s.T).1.le)
  have hq := h.power (hr.aperture.trans (hr.le.trans hr.within))
  have hv := h.sensor.sensor hd
  refine ⟨ht,?_⟩
  rcases le_total u (μ s.T*r) with hu|hu
  · have hn : Wall.Room F s n u r := ⟨hr.pos,hr.upper,hu,hr.resolve,hr.threshold,hr.cubic⟩
    have hi : 34*(μ s.T*r) ≤ 1 := by
      have hb := hr.le
      unfold δ at hb
      linarith only [hb,hr.mem.2]
    obtain ⟨W,hw,hw'⟩ := hn.restore h.ready h.enlarged h.slow h.quarter hf
      (regular hh h.holder hi) hc
    have hy := Cube.paid hn h.packing h.ready h.enlarged h.quarter hq hf hw hw' hv
      (h.mesh.sensor.trans hr.aperture) hd rfl
    rw [sub_add_cancel] at hy
    refine Or.inl ⟨?_,Frame.paid_mean s.P.free h.ready.smooth hf.toCompactSource hf.nonneg hy⟩
    have hm : u ≤ δ*r := hu.trans hr.le
    have hi' : r - ‖x‖ ≤ F.ρ := by linarith only [(abs_le.mp he).1]
    unfold δ at hm
    linarith only [hm,h.mesh.size,hi',hx.1,h.pos]
  obtain ⟨W,hw,hw'⟩ := Cube.empty hr h.mesh.base h.slice h.quarter hf hl hu
  have hy := Cube.paid hr h.packing h.mesh.base h.slice h.quarter hq (hf.blank F u 0)
    hw hw' hv (h.mesh.sensor.trans hr.aperture) hd rfl
  rw [sub_add_cancel] at hy
  exact Or.inr ((bulk_le s.P.free h.ready.smooth hf u _).trans
    (Frame.paid_mean s.P.free h.ready.smooth (hf.blank F u 0).toCompactSource
      (hf.blank F u 0).nonneg hy))

end Station

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
