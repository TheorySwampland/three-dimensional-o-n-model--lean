module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry.Capacity
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-! Maximize the usable radius below the common depth. No
countability assumption on the visit filter or monotonicity of
the available experiments is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry

open Filter MeasureTheory Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (Track layers)
open Chain.Scale.Report.Gain.Temporal (Realized)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Meet (PositiveScale window depth)
open Meet.Weight (actual)
open Real (exp)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε κ : ℝ}
    {l₀ l : Filter ℕ} {w J α : ℕ → ℝ} {y : ℕ → Letters A} {v : Letters A}
    {R S a : ℕ → ℕ}

open Chain.Scale.Report.Gain.Interior (Available)

theorem covered_radius (hw : PositiveScale l₀ w) (hJ : Common l₀ w J)
    (hv : Available ν hc ε l₀ w (layers y)) (ht : Track l₀ w K v (layers y) κ) (L : ℕ) :
    ∃ R : ℕ → ℕ, (∀ᶠ s in l₀, Fits ν hc y ε L J s (R s)) ∧
      (window w =o[l₀] fun s => (R s:ℝ)) ∧
      ∀ s r, r ≤ s → Fits ν hc y ε L J s r → r ≤ R s := by
  let P := Fits ν hc y ε L J
  let R (s : ℕ) := Nat.findGreatest (P s) s
  refine ⟨R,?_,depth_room hw ?_,fun _ _ hs hh => Nat.le_findGreatest hs hh⟩
  · filter_upwards [fits_depth hw hJ hv ht L 1] with s hs
    exact Nat.findGreatest_spec hs.1 hs.2
  intro T
  filter_upwards [fits_depth hw hJ hv ht L T] with s hs
  exact Nat.le_findGreatest hs.1 hs.2

theorem radius_top (hw : PositiveScale l₀ w)
    (ho : window w =o[l₀] fun s => (R s:ℝ)) : Tendsto R l₀ atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [depth_fits ho 1,hw.window_top.eventually_ge_atTop (n:ℝ)] with s hs hn
  apply le_trans _ hs
  exact Nat.cast_le.mp (hn.trans (by simpa using Meet.lower_depth w 1 s))

theorem placed (hJ : Common l₀ w J) (hr : ∀ᶠ s in l₀, 4*(R s:ℝ)+2 ≤ J s) :
    ∀ᶠ s in l₀, s - (R s+1) + (R s+1) = s := by
  filter_upwards [hr,hJ.within (fun _ => True) (.of_forall fun _ => trivial)] with s hs hle
  have hi := hle.trans (Nat.cast_le.mpr (reach_le_index _ _))
  exact Nat.sub_add_cancel ((Nat.cast_le (α := ℝ)).mp
    (by push_cast; linarith only [hs,hi,Nat.cast_nonneg (α := ℝ) (R s)]))

theorem placed_spans (hJ : Common l₀ w J)
    (hr : ∀ᶠ s in l₀, 4*(R s:ℝ)+2 ≤ J s)
    (ha : ∀ᶠ s in l₀, a s + (R s+1) = s) :
    Spans l₀ l₀ a R := by
  intro P hP
  filter_upwards [ha,hr,hJ.within P hP] with s hs hi hp i h
  have hh : Nat.dist s (a s+i) ≤ 3*R s+1 := by
    unfold Nat.dist
    omega
  have hle : 3*R s+1 < reach P s := by
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    linarith only [hi,hp,Nat.cast_nonneg (α := ℝ) (R s)]
  exact inside (hh.trans_lt hle)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry
end
