module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing.Partition

/-! Record the two nonnegative scalar factors on a strand. Each coupling is a smooth function of these readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open Rotation (turn snapshot rate)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

def radii (s : ℝ) (x : Snapshot N V E) (e : Leaf.Bond E) :=
  if e.2 then G.amp x.1 true e.1 else G.T x.1 s x.2 true e.1

def coupling (s : ℝ) (r : Leaf.Bond E → ℝ) :=
  Leaf.strength (fun i => r (i,true)) s (fun i => r (i,false))

def box (K : ℝ) : Set (Leaf.Bond E → ℝ) :=
  Set.Icc 0 (fun _ => max K 2)

theorem box_mem {s K : ℝ} {x : Snapshot N V E} (h : Good G s K x)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) (π/2)) :
    radii G s (snapshot G θ x) ∈ box K := by
  obtain ⟨hc,ht⟩ := h θ hθ
  constructor
  · rintro ⟨i,p⟩
    cases p <;> exact norm_nonneg _
  rintro ⟨i,p⟩
  cases p
  · exact (ht i).2.trans (le_max_right _ _)
  exact (hc.amp G true i).trans (le_max_left _ _)

theorem coupling_nonneg {s K : ℝ} (hs : 0 < s) (r : Leaf.Bond E → ℝ) (hr : r ∈ box K) :
    0 ≤ coupling s r :=
  Leaf.strength_nonneg (fun i => hr.1 (i,true)) hs (fun i => hr.1 (i,false))

variable [Fintype E]

theorem coupling_smooth (s : ℝ) : ContDiff ℝ 1 (coupling (E := E) s) := by
  refine contDiff_pi.mpr ?_
  rintro ⟨i,p⟩
  cases p <;> simp only [coupling, Leaf.strength, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

variable [Fintype V]

def pressure (t : E → ℝ) (s : ℝ) (r : Leaf.Bond E → ℝ) :=
  Moderate.Exchange.tableGain (Leaf.src G.u G.v) (Leaf.dst V) (coupling s r) (Leaf.bias t) 1

theorem pressure_radii (t : E → ℝ) (s : ℝ) (x : Snapshot N V E) :
    pressure G t s (radii G s x) = G.gain t s x := rfl

theorem pressure_lipschitz (t : E → ℝ) {s : ℝ} (hs : 0 < s) (K : ℝ) :
    ∃ L, LipschitzOnWith L (pressure G t s) (box K) :=
  table_lipschitz (Leaf.src G.u G.v) (Leaf.dst V) (Leaf.bias t)
    (show IsCompact (box (E := E) K) from isCompact_Icc) (coupling_smooth s) (coupling_nonneg hs)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing
end
