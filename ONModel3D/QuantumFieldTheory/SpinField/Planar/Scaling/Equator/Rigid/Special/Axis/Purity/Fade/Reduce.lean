module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Restriction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Reduce
import Mathlib.Tactic.GCongr

/-! A smooth pair of layer vectors tests a nonnegative reading up to
the sum of the costs of its discarded digits. Every intermediate reading
remains nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane (Bit data sample block)
open Equator.Plane.Bridge (Config Row area hit)
open Equator.Loop.Time.Light.Edge (Smooth Reduced toll toll_sum toll_nonneg average_onRegion)
open Equator.Plane (block_mono mem_block)
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {B : Finset UniqueCFT.Entropy.Sweep.Site} {p : Index} {d : ℕ} {s : Finset Bit}

private theorem peel (hs : s ⊆ Patch.total p)
    (hlo : block d B ⊆ s) (hhi : s ⊆ block p.2.2 B)
    (M : Matrix (Row s) (Row s) ℂ) (hm : ∀ x y, 0 ≤ M x y) :
    ∃ N : Matrix (Row (block d B)) (Row (block d B)) ℂ, ‖N‖ ≤ ‖M‖ ∧
      (∀ x y, 0 ≤ N x y) ∧
      ∀ (x y : Wave.Layer p) (a b : ℝ), Smooth B d p x a → Smooth B d p y b →
        ‖⟪x,Wave.onRegion hs M y⟫_ℂ - ⟪x,Wave.onRegion (hlo.trans hs) N y⟫_ℂ‖ ≤
          4*‖M‖*a*b*∑ i ∈ s \ block d B, toll i := by
  revert hs hlo hhi M hm
  refine Finset.strongInductionOn s ?_
  intro s ih hs hlo hhi M hm
  by_cases he : s ⊆ block d B
  · have he' := Finset.Subset.antisymm he hlo
    subst s
    refine ⟨M,le_rfl,hm,?_⟩
    intro x y a b hx hy
    simp
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp he
  have hmem := (mem_block.mp (hhi hi)).1
  have hd : d ≤ i.2 := le_of_not_gt fun h => hi' (mem_block.mpr ⟨hmem,h⟩)
  have hl : block d B ⊆ s.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun e => hi' (e ▸ hj),hlo hj⟩
  let hu := (Finset.erase_subset i s).trans hs
  obtain ⟨M',hM',hstep⟩ := average_onRegion hs hi M
  obtain ⟨N,hN,hn,hrest⟩ := ih _ (Finset.erase_ssubset hi) hu hl
    ((Finset.erase_subset i s).trans hhi) M' (average_nonneg hs hi hm hstep)
  refine ⟨N,hN.trans hM',hn,?_⟩
  intro x y a b hx hy
  have ha := (norm_nonneg _).trans hx.1
  have hb := (norm_nonneg _).trans hy.1
  have hloc := Edge.one_error hs hi M M' hM' hstep x y hx.1 hy.1
    (hx.2 i _ hmem hd) (hy.2 i _ hmem hd)
  have hcost : 0 ≤ ∑ j ∈ s.erase i \ block d B, toll j :=
    Finset.sum_nonneg fun _ _ => toll_nonneg _
  have hsum : (∑ j ∈ s \ block d B, toll j) = toll i + ∑ j ∈ s.erase i \ block d B, toll j := by
    rw [Finset.erase_sdiff_comm,Finset.add_sum_erase _ _ (Finset.mem_sdiff.mpr ⟨hi,hi'⟩)]
  rw [hsum,mul_add]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪x,Wave.onRegion hu M' y⟫_ℂ _).trans
    (add_le_add hloc ((hrest x y a b hx hy).trans ?_))
  gcongr

theorem reduced (hd : d ≤ p.2.2) (hs : block p.2.2 B ⊆ Patch.total p)
    (M : Matrix (Row (block p.2.2 B)) (Row (block p.2.2 B)) ℂ)
    (hM : ‖M‖ ≤ 1) (hm : ∀ x y, 0 ≤ M x y) :
    ∃ N : Matrix (Row (block d B)) (Row (block d B)) ℂ, ‖N‖ ≤ 1 ∧
      (∀ x y, 0 ≤ N x y) ∧
      Reduced B d p 1 (Wave.onRegion hs M) (Edge.Coarse.act (block d B) N p) := by
  have hlo : block d B ⊆ block p.2.2 B := block_mono hd (Finset.Subset.refl _)
  obtain ⟨N,hN,hn,h⟩ := peel hs hlo (Finset.Subset.refl _) M hm
  refine ⟨N,hN.trans hM,hn,?_⟩
  rw [Edge.Coarse.act_of_subset N (hlo.trans hs)]
  intro x y a b hx hy
  have ha := (norm_nonneg _).trans hx.1
  have hb := (norm_nonneg _).trans hy.1
  have hcost : 0 ≤ ∑ j ∈ block p.2.2 B \ block d B, toll j :=
    Finset.sum_nonneg fun _ _ => toll_nonneg _
  have hsum := toll_sum B p.2.2 d
  refine (h x y a b hx hy).trans ?_
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade
end
