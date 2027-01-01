module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Exact.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Charge
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Avoid one countable exceptional set for all four entries at
every node. The same center and the same aperture parameter are
retained in the two generations which share a clipped prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Exact

open Set Metric Real
open scoped Pointwise

variable {u w p q a b r t s : ℝ} {n j k N : ℕ} {e z : ℂ} {E F : Set ℂ}

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Time Filter
open Refined.Cell (InteriorExact ExteriorExact Dilates)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {f : ℝ → Set ℂ}

local notation "P" => planeNet G.net
local notation "I₀" => Ioo (1:ℝ) 2

open MeasureTheory

def aperture (k n j : ℕ) (inside : Bool) (t : ℝ) :=
  if inside then Fan.window k (multiplier t) n j else Fan.parent (Fan.window k (multiplier t)) n j

def piece (k : ℕ) (p q : ℝ) (n j : ℕ) (i b : Bool) (t : ℝ) :=
  aperture k n j i t ∩ Fan.region p q (Fan.angle k n j + if b then Fan.width k n else 0)

theorem piece_path (h : Fan.Strip p q u) (hl : q ≤ 1-u/4) (hk : 0 < k)
    (hw : u ≤ Fan.width k n) (j : ℕ) (i b : Bool) :
    Path u q (piece k p q n j i b) := by
  cases i
  · exact parent h hl hk hw j _
  exact clipped h hl hk hw j _

structure Choice (M : Set ℂ → VonNeumannAlgebra H) (k N : ℕ) (p q u t : ℝ) : Prop where
  index : t ∈ I₀
  valid : ∀ n ≤ N, ∀ j i b, Both M (outer q u t) (piece k p q n j i b t)

theorem choose [TopologicalSpace.SeparableSpace H] (g : Lower.Source G τ V) (hm : Dilates G)
    (h : Fan.Strip p q u) (hl : q ≤ 1-u/4) (hk : 0 < k)
    {c : ℝ} (hc : c ≤ 1/16) (hh : Fan.Height k N c u) :
    ∃ t, Choice P k N p q u t := by
  let bad (n : Fin (N+1)) (j : ℕ) (i b : Bool) :=
    {t ∈ I₀ | ¬ Both P (outer q u t) (piece k p q n.val j i b t)}
  have hn (n : Fin (N+1)) : u ≤ Fan.width k n.val := by
    have he : 0 < count k n.val := by unfold count; positivity
    have hi := Fan.at_level h hk hc hh (Nat.le_of_lt_succ n.isLt) he
    linarith only [hi.thin,h.positive]
  have he (n : Fin (N+1)) (j : ℕ) (i b : Bool) : (bad n j i b).Countable :=
    (piece_path h hl hk (hn n) j i b).exception g hm
  have hd : (⋃ n, ⋃ j, ⋃ i, ⋃ b, bad n j i b).Countable :=
    countable_iUnion fun n => countable_iUnion fun j => countable_iUnion fun i =>
      countable_iUnion fun b => he n j i b
  by_contra ha
  have hi : (Ioo (1:ℝ) 2).Countable := by
    refine hd.mono fun t ht => ?_
    by_contra hn
    refine ha ⟨t,ht,fun m h₀ j i b => by_contra fun hb => hn ?_⟩
    exact mem_iUnion.mpr ⟨⟨m,Nat.lt_succ_of_le h₀⟩,mem_iUnion.mpr ⟨j,
      mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨b,ht,hb⟩⟩⟩⟩
  have h₀ := hi.measure_zero volume
  rw [Real.volume_Ioo] at h₀
  exact (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 2-1)).ne' h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Exact
end
