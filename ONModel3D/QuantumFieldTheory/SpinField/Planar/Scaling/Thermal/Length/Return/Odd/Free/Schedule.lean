module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Zero.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Edge.Weight

/-! The normalized expansion on a thermal row. Each
coefficient and both partition factors use the same active
state before taking the next row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

namespace Free
open Collision Collision.Replica Collision.Replica.Free

open Filter NonGaussian

variable {ν : State} {v w : Dose} {a b : Site → ℝ} {L u : ℝ} {S : Site → Site → Prop}
    {P N : Legs}

theorem Scale.physical_le (h : Scale ν v a b) (hν : Active ν)
    (hv : 0 ≤ v) (hd : Separated ν v a b S) (he : Chain.Allowed v S P N) :
    physical ν v P N ≤ mass ν v * (P.length.factorial : ℝ) * Probe.load a b P N := by
  refine le_of_tendsto_of_tendsto (tendsto_physical hν v P N)
    (((tendsto_mass hν v).mul_const (P.length.factorial : ℝ)).mul_const (Probe.load a b P N)) ?_
  filter_upwards [inside_eventually P, inside_eventually N] with Λ hp hn
  have hs := Scale.restrict h hν hv Λ
  have hr := hs.allowed (field_nonneg Λ hv) (Separated.restrict hd hν Λ) (allowed_restrict he Λ)
  have ht := Probe.weighted (graphOf hν Λ) (field_nonneg Λ hv) (trim Λ P) (trim Λ N) id
    (fun i => a i.2.val) (fun j => b j.2.val)
    (fun i _ => (hs.ha i.2).le) (fun j _ => (hs.hb j.2).le) hr
  rw [← hp.trim_length, ← load_trim a b hp hn]
  simp only [List.map_id] at ht
  exact ht

/-- The dose may change sign within its support. The row and separation
conditions refer to its absolute value. -/
theorem Scale.weighted (h : Scale ν |v| a b) (hν : Active ν)
    (hd : Separated ν |v| a b S) (he : Chain.Allowed ⇑|v| S P N) :
    |physical ν v P N| ≤ mass ν |v| * (P.length.factorial : ℝ) * Probe.load a b P N :=
  (abs_physical_le hν v P N).trans (Scale.physical_le h hν (abs_nonneg v) hd he)

theorem Schedule.vacuum (h : Schedule ν v w a b L u S) (hν : Active ν)
    (hv : 0 ≤ v) (hw : 0 ≤ w) :
    mass ν (v+w) ≤ Real.exp (4*u*L) * mass ν v * mass ν w :=
  le_of_tendsto_of_tendsto (tendsto_mass hν (v+w))
    (((tendsto_mass hν v).const_mul (Real.exp (4*u*L))).mul (tendsto_mass hν w))
    (.of_forall fun Λ => (Schedule.restrict h hν hv hw Λ).vacuum (field_nonneg Λ hv) (field_nonneg Λ hw))

/-- Normalize by the actual mass of the ring being removed. Only this
ring needs a common sign, while the remaining dose is unrestricted. -/
theorem Schedule.normalized (h : Schedule ν |v| |w| a b L u S)
    (hν : Active ν) (hw : 0 ≤ w ∨ w ≤ 0)
    (he : Chain.Allowed ⇑(|v|+|w|) S P N) {d : ℕ} (hp : P.length ≤ d) (hn : N.length ≤ d) :
    |physical ν (v+w) P N / mass ν w - Collision.Replica.Free.linear ν v w P N| ≤
      mass ν |v| * Chain.loss d L u * Probe.load a b P N := by
  have ht := (tendsto_physical hν (v+w) P N).div (tendsto_mass hν w) (mass_pos ν w).ne'
  refine le_of_tendsto_of_tendsto (ht.sub (tendsto_linear hν v w P N)).abs
    (((tendsto_mass hν |v|).mul_const (Chain.loss d L u)).mul_const (Probe.load a b P N)) ?_
  filter_upwards [inside_eventually P, inside_eventually N] with Λ hP hN
  have hs := Schedule.restrict h hν (abs_nonneg v) (abs_nonneg w) Λ
  have ha := allowed_restrict he Λ
  rw [field_abs, field_abs] at hs
  rw [field_add, field_abs, field_abs] at ha
  have hi := hs.normalized (hw.imp (field_nonneg Λ) (field_nonpos Λ)) ha
    ((trim_length Λ P).trans hp) ((trim_length Λ N).trans hn)
  rw [load_trim a b hP hN] at hi
  exact hi

end Free

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
