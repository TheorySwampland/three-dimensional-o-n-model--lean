module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Line.Divide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Real.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One-column approximation by opening the point sensor at a larger radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov bulk)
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
open Source.Expansion (Segment)
open Single.Pressure (Small Power)
open Source.Expansion (Leg Posted Family raw Taylor)
open Source.Insertion (mean_sub mean_smul mass_pos)
variable {N : ℝ} {W : Family}
open Source.Expansion (actual corrected counter_le half_mem)
open Source.Representation.Wall (span)
open Single (Station reach fixed singleCost)
variable {s : Schedule F.ν B} {n m k : ℕ} {J E : ℝ}

def fee (s : Schedule ν B) := s.fee * (reach s.T)^(-(5:ℝ))

structure Column (F : Frame) {B : ℝ} (s : Schedule F.ν B)
    (a l u K : ℝ) (f g ω : Point 2 → ℝ) : Prop where
  segment : Segment F f g B ((1+K)*F.mass f)
  ready : F.Ready s.P l
  lower : l ≤ reach s.T
  original : Leg F s.P (reach s.T) 0 (actual F a u 0 ω) (s.high*l^(-(7:ℝ)))
  opened : ∀ r ∈ Icc l (reach s.T),
    Leg F s.P (reach s.T) 0 (corrected F a (max u r) r 0 ω) (s.high*r^(-(7:ℝ)))
  paid : ∀ t : ℝ, |t| ≤ 1 →
    let i := affine f g t
    Paid (F.region 0 (Single.fixed s.T)) (F.site i) (actual F a u 0 ω i) (singleCost s) ∧
    ∀ r ∈ Icc l (reach s.T), Paid (F.region 0 (Single.fixed s.T)) (F.site i)
      (actual F a u 0 ω i - corrected F a (max u r) r 0 ω i) (fee s * r^(s.σ/2))

theorem column (h : Station F s n m k a q t l u C J E) (hρ : F.ρ = l^2)
    (hc : |F.correction 1 0 ω/a| ≤ s.D) (hp : Segment F f g B ((1+K)*F.mass f))
    (hh : ∀ t, |t| ≤ 1 → Single.Regular s (affine f g t)) :
    Column F s a l u K f g ω := by
  have hu : u ∈ Icc l (reach s.T) := ⟨h.lower,h.small⟩
  have hb : 8*reach s.T ≤ 1 := by linarith only [Single.reach_le s.T,Single.fixed_small s.T]
  have hb' : reach s.T ≤ 1 := by linarith only [hb]
  have he (w) (hw : w ∈ Icc l (reach s.T)) : F.Transition s.T w w s.C a q t :=
    h.slice.chain s.T w ⟨hw.1,hw.2.trans hb'⟩ w
      ⟨le_rfl,by linarith only [h.mesh.base.positive,hw.1]⟩
  refine ⟨hp,h.mesh.base,h.lower.trans h.small,?_,fun r hr => ?_,fun x hx => ?_⟩
  · exact Source.Expansion.actual_leg h.mesh.base hρ hu hb (he _ hu) h.slice.size s.field
      (counter_le h.slice hc ⟨le_rfl,h.lower⟩ (h.small.trans hb') s.T)
  · have hm := max_le h.small hr.2
    exact Source.Expansion.corrected_leg
      (h.mesh.base.extend hr.1 (by linarith only [hb,hr.2])) ⟨le_max_right ..,hm⟩ hb
      (he _ ⟨h.lower.trans (le_max_left ..),hm⟩) h.slice.size s.field
      (counter_le h.slice hc ⟨hr.1,le_max_right ..⟩ (hm.trans hb') s.T)
  have hi := Single.fixed_small s.T
  have hr := Single.regular (hh x hx) h.holder
    (show 34*reach s.T ≤ 1 by linarith only [hi,Single.reach_le s.T])
  exact Source.Expansion.comparison h.slice h.mesh.base
    (Source.Representation.Wall.ratio s.T (span s.T/2))
    (by linarith only [hi,Single.fixed_pos s.T]) s.exponent h.slow
    s.edge s.pos (hp.positive _ hx) s.holder (by rw [Frame.position_zero]; exact hr) hc hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
