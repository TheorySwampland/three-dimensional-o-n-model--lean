module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Overlay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Exact.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The finite catalogue of four marked sets per node, using the
same aperture and chart parameter at every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh

open Set Metric
open Refined.Cell (tile tile_mem code code_mem algebra Resolves Fine)
open Refined.Transverse (Circles)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {V E : Set ℂ} {r b q p u t c : ℝ} {N k n j : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}

open Twist.Exact (outer piece piece_path)
open Twist.Fan (Strip Height)

abbrev Key (k N : ℕ) := (n : Fin (N+1)) × Fin (count k n.val) × Bool × Bool

def family (k N : ℕ) (p q t : ℝ) (a : Key k N) :=
  piece k p q a.1.val a.2.1.val a.2.2.1 a.2.2.2 t

def key (k : ℕ) (hn : n ≤ N) (hj : j < count k n) (i d : Bool) : Key k N :=
  ⟨⟨n,Nat.lt_succ_of_le hn⟩,⟨j,hj⟩,i,d⟩

structure Setting (M : Set ℂ → VonNeumannAlgebra H) (k N : ℕ) (p q u t c : ℝ) : Prop where
  choice : Exact.Choice M k N p q u t
  strip : Strip p q u
  gap : q ≤ 1-u/4
  positive : 0 < k
  small : c ≤ 1/16
  height : Height k N c u

namespace Setting

variable (h : Setting M k N p q u t c)
include h

theorem margin : q < Exact.chart q u t ∧ Exact.chart q u t ≤ 1-u/8 := by
  have hp := h.strip.positive
  have hm := Exact.room ⟨hp,h.strip.narrow⟩ h.choice.index
    (h.strip.core.trans_le h.strip.order) h.gap
  exact ⟨by linarith only [hm.1,hp],hm.2⟩

theorem radius : 0 < Exact.chart q u t :=
  (h.strip.core.trans_le h.strip.order).trans h.margin.1

theorem path (a : Key k N) :
    Exact.Path u q (fun t => family k N p q t a) := by
  have hl := Fan.at_level h.strip h.positive h.small h.height
    (Nat.le_of_lt_succ a.1.isLt) a.2.1.isLt
  exact piece_path h.strip h.gap h.positive
    (by linarith only [hl.thin,h.strip.positive]) a.2.1.val _ _

theorem listing : Listing (outer q u t) (family k N p q t) := by
  have hi := h.choice.index
  exact ⟨fun a => (h.path a).opened t hi,
    fun a => ((h.path a).bound t hi).trans (ball_subset_ball h.margin.1.le),
    fun a => (h.path a).circles t hi⟩

end Setting

local notation "V₀" => outer q u t
local notation "W₀" => Fan.window k (Exact.multiplier t)
local notation "G₀" => family k N p q t

theorem elements {K : Finset ℂ} (g : Cell.Chart M V₀ (overlay V₀ G₀ b K))
    (hn : n ≤ N) (hj : j < count k n) :
    Resolves V₀ (overlay V₀ G₀ b K)
      (Fan.before p q (Fan.angle k n j) (Fan.parent W₀ n j)) ∧
    Resolves V₀ (overlay V₀ G₀ b K)
      (Fan.after p q (Fan.angle k n j) (Fan.width k n) (W₀ n j)) := by
  constructor
  · have hd := g.resolves (.inl (key k hn hj false false))
    change Resolves _ _ (Fan.parent W₀ n j ∩ Fan.region p q (Fan.angle k n j + 0)) at hd
    rwa [add_zero] at hd
  exact g.resolves (.inl (key k hn hj true true))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh
end
