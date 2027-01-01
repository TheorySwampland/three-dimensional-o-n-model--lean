module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Stream
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Plate.Edge
import Mathlib.Tactic.Abel

/-! For a fixed finite grid it suffices to pass to the limit on singleton pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Level.Read (SlitBound slit_prepared)
open Level.Read.Mix (gain direction norm_direction)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {X : ℕ → H} {P Q R B E L A : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {s t C u : ℝ}

open Refined.Valuation (four edge Cut Separation Grid)
open Refined.Refinement (Ignores)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Finset ι} {test : ι → ι → Prop}
    {f : Finset ι → ℝ} {g : ℕ → Finset ι → ℝ}

theorem edge_limit (p : Grid ι) (d : Separation test (fun _ _ => False))
    (h : ∀ U i j, Cut test (· ⊆ S) U {i} {j} →
      Tendsto (fun n => four (g n) U {i} {j}) atTop (𝓝 (four f U {i} {j})))
    (hp : ∀ i j, p.separated i j → test i j)
    (hf : Ignores S f) (hg : ∀ n, Ignores S (g n)) (A : Finset ι) :
    Tendsto (fun n => edge (p.energy (g n)) A / 2) atTop (𝓝 (edge (p.energy f) A / 2)) := by
  classical
  let J := {z : Finset ι × ι × ι // Cut test (· ⊆ S) z.1 {z.2.1} {z.2.2}}
  let b (n : ℕ) (z : J) := |four (g n - f) z.val.1 {z.val.2.1} {z.val.2.2}|
  have hb (z : J) : Tendsto (fun n => b n z) atTop (𝓝 0) := by
    simpa only [b,Valuation.four_sub,sub_self,abs_zero] using
      ((h _ _ _ z.property).sub_const (four f z.val.1 {z.val.2.1} {z.val.2.2})).abs
  have he : Tendsto (fun n => ∑ z, b n z) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun z _ => hb z)
  have hl := he.const_mul (Plate.price p)
  rw [mul_zero] at hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hl
  have hn : Ignores S (g n - f) := by
    intro Z
    rw [Pi.sub_apply,Pi.sub_apply,hg n Z,hf Z]
  have hs (U i j) (h' : Cut test (· ⊆ S) U {i} {j}) :
      |four (g n - f) U {i} {j}| ≤ ∑ z, b n z :=
    Finset.single_le_sum (f := b n) (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨(U,i,j),h'⟩ : J))
  have hu := Plate.edge d (Finset.sum_nonneg (s := Finset.univ) (f := b n) fun _ _ => abs_nonneg _)
    hs hp hn A
  have hz : p.energy (g n - f) = p.energy (g n) - p.energy f := by
    rw [Grid.energy,p.sub,Grid.energy,Grid.energy]
    abel
  rw [hz,Valuation.edge_sub,Pi.sub_apply,sub_div] at hu
  rw [Real.norm_eq_abs]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage
end
