module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Error
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The data over which the radial estimates must be uniform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Filter
open Latitude (widths belt)
open Bow.Fan (Sweep Wide Chart radialSize)
open scoped Topology

structure Input (C D : ℝ) where
  θ : ℝ
  β : ℝ
  X : ℝ → Set ℂ
  Y : ℝ → Set ℂ
  g : Chart
  δ : ℝ
  u : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  F : ℝ → ℂ
  angle : θ ∈ belt
  sweep : Sweep C β X Y g
  wide : Wide θ g
  radial : ∀ r ∈ widths, |radialSize θ g r-r| ≤ 1/1000
  small : δ ∈ Ioc (0:ℝ) 1
  range : u ∈ Ioc (0:ℝ) 10
  chord : a ∈ Ioc (0:ℝ) (min u δ)
  left : |b| * u ≤ δ*a^2
  right : |c| * u ≤ δ*a^2
  marker : Sampling D g u b F

variable {C D : ℝ}

namespace Input

def basis (C D : ℝ) := Filter.comap (δ : Input C D → ℝ) (𝓝[>] 0)

def scale (i : Input C D) := i.δ*i.a

theorem pos (i : Input C D) : 0 < i.scale := mul_pos i.small.1 i.chord.1

theorem side (i : Input C D) : i.a ≤ i.u := i.chord.2.trans (min_le_left ..)

theorem short (i : Input C D) : i.a ≤ i.δ := i.chord.2.trans (min_le_right ..)

theorem low (i : Input C D) {x : ℝ} (h : |x| * i.u ≤ i.δ*i.a^2) : |x| ≤ i.scale := by
  apply le_of_mul_le_mul_right _ i.chord.1
  exact (mul_le_mul_of_nonneg_left i.side (abs_nonneg _)).trans
    (h.trans (by unfold scale; exact le_of_eq (by ring)))

theorem unit (i : Input C D) : i.scale ≤ 1 :=
  (mul_le_mul i.small.2 (i.short.trans i.small.2) i.chord.1.le zero_le_one).trans (one_mul _).le

theorem vanishes : Tendsto (δ : Input C D → ℝ) (basis C D) (𝓝 0) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

theorem decays : Tendsto scale (basis C D) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds vanishes
  · exact fun i => i.pos.le
  exact fun i => mul_le_of_le_one_right i.small.1.le (i.short.trans i.small.2)

theorem scale_bound : Bound (basis C D) (fun i _ => i.scale) :=
  Bound.scalar (A := 1) (Eventually.of_forall fun i => by rw [abs_of_pos i.pos]; exact i.unit)

theorem base_bound : Bound (basis C D) (fun i _ => i.a) :=
  Bound.scalar (A := 1) (Eventually.of_forall fun i => by
    rw [abs_of_pos i.chord.1]; exact i.short.trans i.small.2)

theorem close {x : Input C D → ℝ} (h : ∀ i, |x i| ≤ i.scale) :
    Close (basis C D) scale (fun i _ => x i) (fun _ _ => 0) := by
  refine ⟨Bound.scalar (A := 1) (Eventually.of_forall fun i => (h i).trans i.unit),
    Bound.const 0,Bound.scalar (A := 1) ?_⟩
  filter_upwards with i
  rw [sub_zero,abs_div,abs_of_pos i.pos,div_le_iff₀ i.pos,one_mul]; exact h i

theorem tight {f g : Input C D → ℝ → ℝ} (h : Close (basis C D) scale f g)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in basis C D, Tight (ε*i.a) (fun r => f i r - g i r) := by
  apply h.fit (Eventually.of_forall pos)
  intro A
  have hh := (vanishes (C := C) (D := D)).const_mul A
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (ge_mem_nhds he)] with i hi
  rw [scale,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hi i.chord.1.le

end Input

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
