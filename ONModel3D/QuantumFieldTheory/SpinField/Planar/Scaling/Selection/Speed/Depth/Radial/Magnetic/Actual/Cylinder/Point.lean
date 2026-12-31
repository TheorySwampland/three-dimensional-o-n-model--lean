module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Profile
import Mathlib.Tactic.Positivity

/-! At each step take the incoming potential and the outgoing
law together, with their budgets on the same time window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference Critical
open Meet.Reading (Hilbert positive)
open Meet.Reading.Orbit
open LocalTest (regular)
open Chain.Scale.Report.Gain.Carrier (Decays canon)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows model_positive)
open Letter.Packet.Field (Model)
open scoped Classical Topology RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {D : Detector A X} {x : X} {U : Ultrafilter ℕ}

open Update.Power (Pair)
open Chain.Scale.Report.Gain.Carrier.Contact (canon_tendsto)
open Letter.Packet (Controlled)

namespace Data

variable (w : Data v D x U)

def next (j : ℤ) (i : ℕ) := w.q i (index w.R j i+1)

theorem next_base (j : ℤ) : Base U (w.next j) v.q := by
  refine ⟨fun i => positive (w.hq i _) w.hκ,model_positive v,fun S y => ?_⟩
  refine (w.words (j+1) S y).congr' ?_
  filter_upwards [inside w.time j] with i hi
  rw [hi.next]
  rfl

def point (j : ℤ) (n i : ℕ) : Pair A (w.S i) :=
  Jet.point w.hκ (w.hq i) (w.Y i) (w.F i) (index w.R j i) n

theorem uniform (j : ℤ) (n : ℕ) :
    Uniform U (w.base j) (w.next j) (w.point j n) := by
  obtain ⟨k,a,hk,hb⟩ := w.backward n
  obtain ⟨B,hB,h₁⟩ := hb 1 one_pos
  refine ⟨k,a,hk,fun b hb => ?_⟩
  obtain ⟨d,hd,hf⟩ := w.forward n (b+1) (by omega)
  obtain ⟨C,hC,h₂⟩ := hf 1 one_pos
  let V := Source.factor d * (C * Axis.growth 1 j)
  let W := B * Axis.growth 1 (j+1)
  have hv : 0 < V := mul_pos (Source.factor_pos hd) (mul_pos hC (Real.exp_pos _))
  have hw : 0 < W := mul_pos hB (Real.exp_pos _)
  refine ⟨d/2,half_pos hd,V+W,add_pos hv hw,?_⟩
  filter_upwards [h₁ (j+1),h₂ j,inside w.time j] with i hrow hfield hi
  constructor
  · exact (hfield.canonical ((w.prob j).positive i) (by omega) hd).mono
      (by omega) le_rfl (le_add_of_nonneg_right hw.le)
  · unfold base row at hrow
    rw [hi.next] at hrow
    exact hrow.mono hw.le le_rfl le_rfl (le_add_of_nonneg_left hv.le)

end Data

namespace Profile

variable {w : Data v D x U} (z : Profile w)

theorem controlled (n : ℕ) (j : ℤ) : Controlled (z.g n j) := by
  obtain ⟨a,k,hk,h⟩ := z.price n
  obtain ⟨C,hC,he⟩ := h 1 one_pos
  exact ⟨a,k,hk,C * Axis.growth 1 j,(mul_pos hC (Real.exp_pos _)).le,fun f =>
    (Real.norm_eq_abs _).trans_le (he j f)⟩

theorem input (j : ℤ) (n : ℕ) :
    Input v U (w.base j) (w.next j) (w.point j n) (z.h n j) (z.g n (j+1)) := by
  refine ⟨w.uniform j n,canon_tendsto (w.prob j).positive (model_positive v)
    (w.words j) (z.field n j),?_,z.controlled n (j+1)⟩
  intro r f
  refine (z.law n (j+1) r f).congr' ?_
  filter_upwards [inside w.time j,w.panel.eventually (eventually_ge_atTop r)] with i hi hr
  rw [sample_apply _ hr,sample_apply _ hr,Data.row,hi.next]
  rfl

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
