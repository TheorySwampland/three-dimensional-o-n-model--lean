module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Back
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Column
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Uniform truncation of a bounded-region reading at fixed digit depth -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config hit)
open NonGaussian (betaChi)
open Light.Plane

variable {ν : ProbabilityMeasure Config}

open Equator.Plane (mem_block)
open scoped Matrix.Norms.L2Operator

variable {B : Finset Sweep.Site} {d : ℕ} {p : Index}

/-- Uniform estimates for the high digits in one plane region. -/
def Smooth (B : Finset Sweep.Site) (d : ℕ) (p : Index) (x : Wave.Layer p) (a : ℝ) : Prop :=
  ‖x‖ ≤ a ∧ ∀ i : Bit, ∀ hi : i ∈ Patch.total p, i.1 ∈ B → d ≤ i.2 →
    ‖average hi x - x‖ ≤ toll i * a

theorem smooth_cylinder {s : Finset Bit} (hs : s ⊆ Patch.total p)
    (z : Row s) (hd : ∀ i ∈ s, i.2 < d) :
    Smooth B d p (sampleAtom p z) 1 := by
  have hx := norm_sampleAtom_le p hs z
  refine ⟨hx,fun i hi _ hi' => ?_⟩
  have hn : i ∉ s := fun h => (hd i h).not_ge hi'
  exact (average_sampleAtom p hs z hi hn).trans (mul_le_mul_of_nonneg_left hx (toll_nonneg _))

theorem smooth_step (hν : IsFreeBoundaryState betaChi ν) (x : Whole ν) :
    Smooth B d p (restrict ν p (step hν x)) ‖x‖ := by
  refine ⟨?_,fun _ hi _ _ => average_step hν p hi x⟩
  exact (((restrict ν p).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (restrict_bound ν p))).trans
      (((step hν).le_opNorm x).trans
        (mul_le_of_le_one_left (norm_nonneg _) (step_norm hν)))

/-- The same reduced reading works on all smooth pairs in the finite row. -/
def Reduced (B : Finset Sweep.Site) (d : ℕ) (p : Index) (K : ℝ)
    (X Y : Wave.Layer p →L[ℂ] Wave.Layer p) : Prop :=
  ∀ x y : Wave.Layer p, ∀ a b : ℝ, Smooth B d p x a → Smooth B d p y b →
    ‖⟪x,X y⟫_ℂ - ⟪x,Y y⟫_ℂ‖ ≤ 4*K*a*b*budget B d

theorem reduced (hd : d ≤ p.2.2) (hs : block p.2.2 B ⊆ Patch.total p)
    (M : Matrix (Row (block p.2.2 B)) (Row (block p.2.2 B)) ℂ)
    {K : ℝ} (hM : ‖M‖ ≤ K) :
    ∃ N : Matrix (Row (block d B)) (Row (block d B)) ℂ, ‖N‖ ≤ K ∧
      Reduced B d p K (Wave.onRegion hs M) (Coarse.act (block d B) N p) := by
  have ht : block d B ⊆ block p.2.2 B := block_mono hd (Finset.Subset.refl _)
  obtain ⟨N,hN,h⟩ := reduce ht hs M
  refine ⟨N,hN.trans hM,?_⟩
  rw [Coarse.act_of_subset N (ht.trans hs)]
  intro x y a b hx hy
  have ha := (norm_nonneg _).trans hx.1
  have hb := (norm_nonneg _).trans hy.1
  have lo {i : Bit} (hi : i ∈ block p.2.2 B \ block d B) : i.1 ∈ B ∧ d ≤ i.2 := by
    obtain ⟨hi,hni⟩ := Finset.mem_sdiff.mp hi
    have hi' := (mem_block.mp hi).1
    exact ⟨hi',le_of_not_gt fun hd' => hni (mem_block.mpr ⟨hi',hd'⟩)⟩
  refine (h x y ha hb hx.1 hy.1
    (fun i hi => hx.2 i _ (lo hi).1 (lo hi).2)
    (fun i hi => hy.2 i _ (lo hi).1 (lo hi).2)).trans ?_
  have hs₀ : 0 ≤ ∑ i ∈ block p.2.2 B \ block d B, toll i :=
    Finset.sum_nonneg fun i _ => toll_nonneg i
  have hk := (norm_nonneg _).trans hM
  have hsum := toll_sum B p.2.2 d
  gcongr

theorem Reduced.back (hν : IsFreeBoundaryState betaChi ν)
    {K : ℝ} (hk : 0 ≤ K) {X Y : Wave.Layer p →L[ℂ] Wave.Layer p}
    (h : Reduced B d p K X Y) {y : Wave.Layer p} (hy : Smooth B d p y 1) :
    ‖Edge.back hν p (X y) - Edge.back hν p (Y y)‖ ≤ 4*K*budget B d := by
  refine back_dist hν p _ _ (mul_nonneg (by positivity) (budget_nonneg B d)) fun u => ?_
  exact (h _ y ‖u‖ 1 (smooth_step hν u) hy).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
