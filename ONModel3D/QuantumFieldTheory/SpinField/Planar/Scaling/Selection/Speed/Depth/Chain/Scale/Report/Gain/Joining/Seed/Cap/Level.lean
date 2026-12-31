module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Ticket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Fiber
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A pressure layer carries the original scalar, its two contact
graphs and the site budget on the parent registration. The same
bound is used at each root of either copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical
open Real (exp)
open Shield.Frontier.Letter (Anchored)
open Spherical.Pressure.Fusion (Budget degree)
variable {I J X Y A : Type} {G : Gas I} {S : Finset I} {H : Gas X}
    {T : Finset (Finset X)} {a : I → ℂ} {u : ℝ} {K j : ℕ}

structure Level (G : Gas I) (S : Finset I) (a : I → ℂ) (H : Gas X)
    (T : Finset (Finset X)) (Y J : Type) (K j : ℕ) (u : ℝ) where
  U : I → Finset Y
  N : Y → Finset Y
  rank : I → ℕ
  d : I → ℕ
  b : ℝ
  localGas : Local G S U N d b a
  order : Set.InjOn rank ↑S
  Q : Gas Y
  F : Gas (Atom I)
  tracks : Tracks G F
  overlap : ∀ i ∈ atoms G S, ∀ k ∈ atoms G S, F.clash i k → ¬ Q.Apart (region U i) (region U k)
  r : Registration (blocks F) (pieces F (atoms G S)) H T J
  up : Y → X
  parents : Parents r up Q (region U)
  lower : Reach Q (atoms G S) (region U) K
  upper : Reach H r.domain r.site K
  w : Atom I → ℝ
  l : J → ℕ
  v : J → ℝ
  bound : Budget F (atoms G S) (fun i => (region U i).image up) (degree d) w
    (u/2*(1/4)^j)
  sites : ∀ x, ∑ i ∈ atoms G S with x ∈ region U i, w i * exp (2*(degree d i:ℝ)) ≤ u*(1/4)^j
  footprint : ∀ i ∈ r.domain, r.site i ⊆ (r.label i).biUnion (fun k => (region U k).image up)
  size : ∀ i ∈ r.domain, (r.site i).card ≤ l i
  nonneg : ∀ i, 0 ≤ v i
  split : ∀ t ∈ pieces F (atoms G S), ∑ i ∈ fiber r.domain r.label t,
    v i * exp (2*(l i:ℝ)) ≤ componentCost w (degree d) t

namespace Level

variable (s : Level G S a H T Y J K j u) {P : Finset Y}

def near (P : Finset Y) := close s.Q (atoms G S) (region s.U) P

def link := adjacent s.Q (atoms G S) (region s.U)

def live (P : Finset Y) (Z : Finset (Atom I)) :=
  pieces s.F (free s.link (s.near P) (atoms G S) Z)

def advance (P : Finset Y) (Z : Finset (Atom I)) := parentsAt s.up P (region s.U) Z

def domain (P : Finset Y) (Z : Finset (Atom I)) :=
  Translation.Vacuum.over s.r.domain s.r.label (s.live P Z)

theorem sizes : ∀ i ∈ atoms G S, (region s.U i).card ≤ degree s.d i :=
  region_size s.localGas.size

theorem second (D : Finset J) (h : D ⊆ s.r.domain) (x : X) :
    ∑ i ∈ D with x ∈ s.r.site i, s.v i * exp (2*(s.l i:ℝ)) ≤ u*(1/4)^j := by
  have he := s.bound.assign s.r.inside s.nonneg s.footprint s.split x
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h)
    (fun i _ _ => mul_nonneg (s.nonneg i) (Real.exp_pos _).le)).trans (he.trans_eq ?_)
  ring

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
