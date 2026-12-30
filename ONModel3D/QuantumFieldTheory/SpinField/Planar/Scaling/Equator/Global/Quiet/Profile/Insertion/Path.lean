module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed local reading can be estimated at every wall in the
physical interval. The exterior test only needs to avoid the final
guard, and the original source stays in the denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set StatisticalMechanics Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Gap.Screen.Positive.Exterior (moved_box)

structure Corridor (F : Frame) (r d : ℝ) (N : ℕ) : Prop where
  start : 0 < r
  order : r ≤ d
  stop : 8*d ≤ 1
  large : 320 ≤ r * exp F.t
  sensor : F.ρ ∈ Ioc 0 (r/2)
  local_size : N ≤ ⌈8*r*exp F.t⌉₊

structure Clear (F : Frame) (d : ℝ) (z : Site) (H : Observable) (M : ℝ) : Prop where
  bounded : IsBoundedObservable H
  price : ∀ σ, |H σ| ≤ M
  region : ∃ S : Finset Site, DependsOn H (S : Set Site) ∧
    Disjoint S (move z (box (8 * Count.inner (exp F.t) d)))

def through (F : Frame) (z : Site) (f : Point 2 → ℝ) (X H : Observable) (u : ℝ) :=
  F.read f (F.blank u z f) (shift z X * H)

variable {F : Frame} {N : ℕ} {r d u v B A M C : ℝ} {z : Site} {X H : Observable}
    {f : Point 2 → ℝ}

theorem inner_mono (t : ℝ) (h : u ≤ v) : Count.inner (exp t) u ≤ Count.inner (exp t) v :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (by norm_num))
    (exp_pos _).le)

theorem Clear.one (F : Frame) (d : ℝ) (z : Site) : F.Clear d z 1 1 :=
  ⟨.of_continuous continuous_const,fun _ => abs_one.le,∅,fun _ _ _ => rfl,by simp⟩

theorem Clear.nonneg (h : F.Clear d z H M) : 0 ≤ M :=
  (abs_nonneg _).trans (h.price (exterior 0))

theorem Clear.outside (h : F.Clear d z H M) (hu : u ≤ d)
    (hl : 5 ≤ Count.inner (exp F.t) u) (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (Count.inner (exp F.t) u) : Set Site)) :
    Outside ⟨z,Count.inner (exp F.t) u,X,hl,hx,hs⟩ H M := by
  obtain ⟨S,hS,hd⟩ := h.region
  exact ⟨h.bounded,h.price,S,hS,Disjoint.mono_right
    (moved_box z (Nat.mul_le_mul_left _ (inner_mono F.t hu))) hd⟩

theorem Corridor.fits (h : F.Corridor r d N) (hu : r ≤ u) (z : Site) (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (Count.inner (exp F.t) r) : Set Site)) :
    ∃ hl : 5 ≤ Count.inner (exp F.t) u,
      F.Fits ⟨z,Count.inner (exp F.t) u,X,hl,hx,dependsOn_box_mono (inner_mono F.t hu) hs⟩ u := by
  have he := exp_pos F.t
  have ht := h.large.trans (mul_le_mul_of_nonneg_right hu he.le)
  have hl : 5 ≤ Count.inner (exp F.t) u := by
    refine Nat.le_floor ?_
    push_cast
    linarith only [ht]
  refine ⟨hl,?_⟩
  have hi := (Count.inner_bounds (by linarith only [ht] : 128 ≤ u*exp F.t)).2.1
  have hb : 8*(Count.inner (exp F.t) u:ℝ)/exp F.t ≤ u/8 :=
    (div_le_iff₀ he).mpr (by linarith only [hi])
  have hm : exp (-F.t) ≤ u/8 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ he]
    linarith only [ht]
  change 8*(Count.inner (exp F.t) u:ℝ)/exp F.t + (F.ρ + exp (-F.t)) ≤ u
  linarith only [hb,hm,h.sensor.2,hu,h.start]

theorem Corridor.step (h : F.Corridor r d N) (hν : IsFreeBoundaryState betaChi F.ν)
    (hc : LocalCost F.ν B C N) (ha : Price.Rate A) (hf : PositiveSource f B)
    (hx : IsBoundedObservable X) (hs : DependsOn X (box (Count.inner (exp F.t) r) : Set Site))
    (ho : F.Clear d z H M) (hu : r ≤ u) (huv : u ≤ v) (hv : v ≤ d) :
    |F.through z f X H u - F.through z f X H v| ≤
      A * prediction X (Count.inner (exp F.t) u) * (M * (expense (8*v) * C)) := by
  obtain ⟨hl,he⟩ := h.fits hu z hx hs
  have ht := mul_le_mul_of_nonneg_right (hu.trans huv) (exp_pos F.t).le
  exact he.step hν h.sensor.1 (h.start.trans_le hu) huv (by linarith only [hv,h.stop])
    (by linarith only [ht,h.large]) hc (h.local_size.trans
      (Nat.ceil_mono (by linarith only [ht]))) hf ha
    (ho.outside (huv.trans hv) hl hx (dependsOn_box_mono (inner_mono F.t hu) hs))

theorem Corridor.terminal (h : F.Corridor r d N) (hν : IsFreeBoundaryState betaChi F.ν)
    (ha : Price.Rate A) (hf : PositiveSource f B)
    (hx : IsBoundedObservable X) (hs : DependsOn X (box (Count.inner (exp F.t) r) : Set Site))
    (ho : F.Clear d z H M) :
    |F.through z f X H d| ≤ A * prediction X (Count.inner (exp F.t) d) * M := by
  obtain ⟨hl,he⟩ := h.fits h.order z hx hs
  exact he.terminal hν h.sensor.1 (h.start.trans_le h.order) hf ha
    (ho.outside le_rfl hl hx (dependsOn_box_mono (inner_mono F.t h.order) hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
