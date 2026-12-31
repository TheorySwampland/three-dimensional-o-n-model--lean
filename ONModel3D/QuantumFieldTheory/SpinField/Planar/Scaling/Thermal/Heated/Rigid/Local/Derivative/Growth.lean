module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Primary

/-! The normalized signed reading has order one in the local magnetic unit. The compensating reading has order zero, since both coefficients are controlled by the chosen record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

open Sequence.Primary (Uniform)
open Sequence (Window)

namespace Derivative

variable {d : Fin 3} {H η c D : ℝ}

theorem Record.primary (a : Record s d K C H η c D)
    (hr : 65*a.j ≤ a.A) (hk : 1 ≤ k) (ha : k*a.j ≤ a.A)
    {M : ℕ} (hM : M ≤ a.j) (hB : 0 < B)
    (hb : Uniform s a.i (K+1) C η B M) :
    LegBound (s.β a.i) (k*(4*a.j)) a.adjusted
      ((8*(65*C*H*D)*B)*(level (s.β a.i) (4*a.j)/level (s.β a.i) (k*(4*a.j)))) := by
  have h := a.setup.window
  have hp := a.level_pos_at hk
  have hL := Sequence.L_pos h.row
  have hj : a.j ≤ k*a.j := Nat.le_mul_of_pos_left _ hk
  have he : 4*(k*a.j) = k*(4*a.j) := by ring
  have hl (g : Flip) : LegBound (s.β a.i) (k*(4*a.j)) (s.baseLeg a.i a.centre a.y g)
      (B*s.L a.i^2/level (s.β a.i) (k*(4*a.j))) := by
    have hs := hb _ a.setup.large h _ a.near.1 _ a.setup.region.second a.near.2 g _
      (hM.trans hj) ha
    rw [he] at hs
    have hg := (h.legs _ a.near.1 _ a.setup.region.second
      (by linarith only [a.near.2,Nat.cast_nonneg (α := ℝ) a.A]) (k*(4*a.j))
      (by have := a.radius; omega) (by omega) g).1
    exact ⟨hg.reader,hg.real,hs⟩
  have hm := adjust_bound s a.i a.centre a.y d (s.ratio a.i a.x a.y) a.pole
    (by positivity : 0 ≤ B*s.L a.i^2/level (s.β a.i) (k*(4*a.j))) hl (a.coefficients hr)
  refine (hm.scale a.cost⁻¹).weaken ?_
  rw [abs_of_pos (inv_pos.mpr a.cost_pos),inv_mul_le_iff₀ a.cost_pos]
  apply le_of_eq
  calc
    _ = 8*(65*C*H*D)*B*(a.gain*a.step*s.L a.i^2)/level (s.β a.i) (k*(4*a.j)) := by ring
    _ = _ := by rw [a.identity]; ring

namespace Run

variable (w : Run s d K C H η c D)

theorem growth : Axial.Growth w.width (s.β ∘ w.index) w.read 1 := by
  refine ⟨fun k hk => ?_,D,(w.pick 0).bounded,fun k hk => ?_⟩
  · filter_upwards [w.fits k] with i hi
    exact ((w.pick i).grown hk hi).reader
  filter_upwards [w.fits k] with i hi
  rw [Real.rpow_one]
  exact ((w.pick i).grown (by omega) hi).strong

theorem primary_growth (b : Insertion.Base ν S hS p) (hs : s.Bounds) :
    Axial.Growth w.width (s.β ∘ w.index) w.aux 0 := by
  obtain ⟨B,hB,M,hb⟩ := Sequence.primary b hs (K+1) C (w.pick 0).setup.positive
  have hD := (w.pick 0).bounded
  have hC := (w.pick 0).setup.window.pos
  have hH := (w.pick 0).setup.probe_pos
  refine ⟨fun k hk => ?_,8*(65*C*H*D)*B,by positivity,fun k hk => ?_⟩
  · filter_upwards [w.fits 65,w.fits k,w.grows.eventually_ge_atTop M,w.late.eventually hb]
      with i hr hi hM hu
    exact ((w.pick i).primary hr hk hi hM hB hu).reader
  filter_upwards [w.fits 65,w.fits k,w.grows.eventually_ge_atTop M,w.late.eventually hb]
    with i hr hi hM hu
  rw [Real.rpow_zero,mul_one]
  exact ((w.pick i).primary hr (by omega) hi hM hB hu).strong

end Run
end Derivative

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
