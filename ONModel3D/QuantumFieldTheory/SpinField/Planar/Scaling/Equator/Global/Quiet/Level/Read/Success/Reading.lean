module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Pure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two measured collars for a branch obtained by an arbitrary
contraction on the far side. Only the upper half cuts and three
scalar excesses are needed in the resulting estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success

open Finset MeasureTheory Real StatisticalMechanics
open Equator.Prior (Cut flat)
open Equator.Prior.Volume (cube above)
open Equator.Plane (layer sample)
open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord.Algebra

variable {n k : ℕ} {Z P Q : Finset Sweep.Site} {V : ℝ}

def reading (hz : Z ⊆ layer n) (hp : P ⊆ layer n) (hq : Q ⊆ layer n) (x : Space n k) : ℝ :=
  ∑ z, Mix.value (part k hp) (part k hq) (port k hz z x)

structure Gate (n : ℕ) (Z P Q : Finset Sweep.Site) where
  C : Finset Sweep.Site
  D : Finset Sweep.Site
  W : Finset Sweep.Site
  E : Finset Sweep.Site
  F : Finset Sweep.Site
  T : Finset Site
  U : Finset Site
  inner : Cut n (Z ∪ C) P E T
  outer : Cut n (Z ∪ D) W F U
  near : P ⊆ W
  edge : C ⊆ W
  far : Q ⊆ F
  left : Disjoint Z C
  right : Disjoint Z D

namespace Gate

variable (g : Gate n Z P Q)

include g

theorem room : Z ∪ g.D ∪ g.W ⊆ layer n := by rw [← g.outer.cover]; exact subset_union_left

theorem base : Z ⊆ layer n :=
  Subset.trans subset_union_left (Subset.trans subset_union_left g.room)

theorem body : g.W ⊆ layer n := Subset.trans subset_union_right g.room

theorem first : P ⊆ layer n := Subset.trans g.near g.body

theorem collar : g.C ⊆ layer n := Subset.trans g.edge g.body

theorem strip : g.D ⊆ layer n :=
  Subset.trans subset_union_right (Subset.trans subset_union_left g.room)

theorem rest : g.F ⊆ layer n := by rw [← g.outer.cover]; exact subset_union_right

theorem last : Q ⊆ layer n := Subset.trans g.far g.rest

theorem gap : Disjoint g.C g.D :=
  (disjoint_union_left.mp g.outer.left).2.symm.mono_left g.edge

theorem apart : Disjoint (Z ∪ g.D ∪ g.W) g.F :=
  disjoint_union_left.mpr ⟨g.outer.right,g.outer.apart⟩

theorem separate : Disjoint P g.F := g.outer.apart.mono_left g.near

theorem record (x : Space n k) :
    reading g.base g.first g.last x ≤ (∑ z, classCost g.collar g.strip (port k g.base z x)) +
      2 * (∑ w, Event.entropy (part k g.first) (port k (union_subset g.base g.collar) w x)) +
      ∑ w, Event.entropy (part k g.body) (port k (union_subset g.base g.strip) w x) := by
  have h (z : Register k Z) :
      Mix.value (part k g.first) (part k g.last) (port k g.base z x) ≤
        classCost g.collar g.strip (port k g.base z x) +
        2 * (∑ i, Event.entropy (part k g.first) (port k (union_subset g.base g.collar) (together g.left z i) x)) +
        ∑ j, Event.entropy (part k g.body) (port k (union_subset g.base g.strip) (together g.right z j) x) := by
    have hc := (disjoint_union_left.mp g.inner.left).2
    have hd := (disjoint_union_left.mp g.outer.right).2
    have hv : ∀ i, port k g.collar i ∈ (join (part k g.first) (part k g.rest)).commutant :=
      fun i => ((part_apart (ha := g.collar) hc).join_right
        (part_apart (g.outer.apart.mono_left g.edge))) (port_mem g.collar i)
    have hw : ∀ j, port k g.strip j ∈ (part k g.rest).commutant :=
      fun j => part_apart hd (port_mem g.strip j)
    refine (value_mono (hc := g.rest) g.far g.separate _).trans
      ((Event.two_project (part_factor k g.first) (part_factor k g.rest) (part_apart g.separate)
        hv hw (ports g.collar g.strip g.gap) (port_total k _) (port_total k _) _).trans ?_)
    simp only [together_port g.base g.collar,together_port g.base g.strip]
    refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
    rw [← together_port g.base g.strip g.right z j]
    exact entropy_outer g.outer.left g.apart g.outer.cover _ _
  have he := sum_le_sum (s := univ) fun z _ => h z
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at he
  exact he.trans_eq (by
    rw [← together_sum g.left,← together_sum g.right])

def scalar (V : ℝ) : ℝ :=
  ∫ σ, excess (Equator.Prior.Sheet.gain n (flat Z) (flat g.C) (flat g.D)) V σ
    ∂(sample n).toMeasure

def inside (V : ℝ) : ℝ :=
  (cube n).expect (above n (Z ∪ g.C) P g.E g.T V)

def outside (V : ℝ) : ℝ :=
  (cube n).expect (above n (Z ∪ g.D) g.W g.F g.U V)

theorem bound {Y : Space n k →L[ℂ] Space n k}
    (hY : ‖Y‖ ≤ 1) (hy : Y ∈ (part k g.room).commutant) (hV : 0 ≤ V) :
    reading g.base g.first g.last (Y (vacuum n k)) ≤
      ‖Y (vacuum n k)‖^2 * (30*V + wiggle n k + 3*exp (-V)) +
      50*exp (-V) + 2*error n k P + error n k g.W +
      g.scalar V + 32*g.inside V + 16*g.outside V := by
  have hm {A : Finset Sweep.Site} (ha : A ⊆ layer n) (h : A ⊆ Z ∪ g.D ∪ g.W) :
      Y ∈ (part k ha).commutant := anti (part_mono h) hy
  have hZ := hm g.base (Subset.trans subset_union_left subset_union_left)
  have hD := hm g.strip (Subset.trans subset_union_right subset_union_left)
  have hW := hm g.body subset_union_right
  have hP := hm g.first (Subset.trans g.near subset_union_right)
  have hC := hm g.collar (Subset.trans g.edge subset_union_right)
  have h₁ := actual g.gap g.left g.right hY hZ hC hD V
  have h₂ := measured g.inner hY (hm (union_subset g.base g.collar)
    (union_subset (Subset.trans subset_union_left subset_union_left)
      (Subset.trans g.edge subset_union_right))) hP hV
  have h₃ := measured g.outer hY (hm (union_subset g.base g.strip) subset_union_left) hW hV
  unfold scalar inside outside
  linarith only [g.record (Y (vacuum n k)),h₁,h₂,h₃]

end Gate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success
end
