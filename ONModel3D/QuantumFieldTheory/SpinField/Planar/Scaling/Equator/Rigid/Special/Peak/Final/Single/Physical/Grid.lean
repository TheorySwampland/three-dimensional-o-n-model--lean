module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Physical.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Check all microscopic thresholds at the smoothing scale. The larger wall cutoffs then follow by inclusion. -/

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
open Equator.Quiet.Profile.Insertion (Frame Rate Edge rate edge pricing)
open Source.Insertion (drift)
open Source.Representation.Wall (width δ μ)
variable {s : Schedule ν B} {n m k : ℕ} {J R V c : ℝ}

open Source

namespace Model

def threshold (Z : Model ν B L) :=
  max 128 (max Z.base.P.size (max Z.n (max Z.m (max Z.k Z.j))))

structure Mesh (Z : Model ν B L) (F : Frame) (l u : ℝ) : Prop where
  time : 0 ≤ F.t
  large : (Z.threshold:ℝ) ≤ F.ρ*exp F.t
  smooth_eq : F.ρ = l^2
  positive : 0 < l
  small : 2*Z.base.P.U*l ≤ 1
  sizes : Sizes Z.base.T u l

variable {Z : Model F.ν B L}

namespace Mesh

variable (h : Mesh Z F l u)
include h

theorem smooth : 0 < F.ρ := h.smooth_eq.symm ▸ pow_pos h.positive _

theorem fine : 2*Z.base.P.U*F.ρ ≤ l := by
  rw [h.smooth_eq,sq,← mul_assoc]
  exact mul_le_of_le_one_left h.positive.le h.small

theorem thin : 8*l ≤ 1 := by
  have he := mul_le_of_le_one_left (half_pos h.sizes.positive).le (Wall.μ_top Z.base.T).2
  linarith only [he,h.sizes.thin,h.sizes.small,reach_le Z.base.T,fixed_small Z.base.T]

theorem ready : F.Ready Z.base.P l := by
  have hu := mul_le_mul_of_nonneg_right Z.base.P.spin.size h.smooth.le
  have hv : Z.base.P.size ≤ Z.threshold := by unfold threshold; omega
  exact ⟨h.time,h.smooth,(Nat.cast_le.mpr hv).trans h.large,
    by linarith only [h.fine,hu,h.smooth],h.thin⟩

theorem above {i : ℕ} (hi : i ≤ Z.threshold) : (i:ℝ) ≤ F.ρ*exp F.t :=
  (Nat.cast_le.mpr hi).trans h.large

theorem price : Z.m ≤ Gradient.radius F := by
  have hm := h.above (i := Z.m) (by unfold threshold; omega)
  exact (Nat.cast_le (α := ℝ)).mp ((by
    linarith only [hm,Nat.cast_nonneg (α := ℝ) Z.m] :
      (Z.m:ℝ) ≤ 4*F.ρ*exp F.t).trans (Nat.le_ceil _))

theorem sensor : Points F Z.base.P Z.C := by
  have hp := h.ready
  exact ⟨⟨hp.time,hp.smooth,hp.fine,by linarith only [hp.smooth,hp.radius],
    by linarith only [h.thin,h.fine]⟩,Z.m,Z.sensor,h.price⟩

theorem ratio : Pressure.Ratio F B Z.K := by
  have hp := h.ready
  intro f g hf hg I hi
  refine Z.ratio rfl h.time h.smooth ((Nat.cast_le (α := ℝ)).mp
    ((h.above (i := Z.j) (by unfold threshold; omega)).trans ?_)) hf hg hi
  exact (mul_le_of_le_one_left (exp_pos _).le (by
    linarith only [h.thin,hp.radius,hp.room])).trans (Nat.le_ceil _)

theorem site (K x : ℝ) :
    Wall.Mesh F (tune Z.base K x) Z.n Z.m l u := by
  have hr := h.ready
  have hv := (hr.radius.trans hr.room)
  have hs : F.ρ ≤ μ Z.base.T*(u/2) := by linarith only [hv,h.sizes.thin,h.smooth]
  have ht := mul_le_mul_of_nonneg_right hs (exp_pos F.t).le
  have hu := mul_le_of_le_one_left (half_pos h.sizes.positive).le (Wall.μ_top Z.base.T).2
  have hi := mul_le_mul_of_nonneg_right (Wall.μ_mem Z.base.T).2
    (half_pos h.sizes.positive).le
  have hj := mul_le_mul_of_nonneg_right hi (exp_pos F.t).le
  have hn := h.above (i := Z.n) (by unfold threshold; omega)
  refine ⟨hr,hs.trans hu,h.price,h.fine,?_,?_,?_,h.smooth_eq.le.trans h.sizes.cubic⟩
  · change l ≤ μ Z.base.T*(u/2)
    linarith only [h.sizes.thin,h.positive]
  · exact le_trans (by norm_num : (128:ℝ) ≤ ((128:ℕ):ℝ))
      ((h.above (by unfold threshold; omega)).trans ht)
  · exact (Nat.cast_le (α := ℝ)).mp ((by
      linarith only [hn,ht,hj,Nat.cast_nonneg (α := ℝ) Z.n] :
        (Z.n:ℝ) ≤ 8*(δ*(u/2))*exp F.t).trans (Nat.le_ceil _))

theorem station (K x : ℝ) (hs : Cloud.Slice F L a q t l)
    (hq : 0 ≤ q) (ht : q ≤ Z.base.σ/2) (he : l^(-q) ≤ exp x) :
    Station F (tune Z.base K x) Z.n Z.m Z.k a q t l u Z.C Z.J (exp x) := by
  rw [← Z.charge] at hs
  exact ⟨h.site K x,h.sensor,Z.packing,Z.separate,
    h.above (by unfold threshold; omega),hs,hq,ht,Z.small,h.sizes.small,h.sizes.thin,he⟩

end Mesh

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
