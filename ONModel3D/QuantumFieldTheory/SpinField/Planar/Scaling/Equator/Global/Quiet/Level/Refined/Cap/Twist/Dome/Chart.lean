module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Dome.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Family
import Mathlib.Tactic.Linarith

/-! Add four fixed disk tests and the two varying annular tests
for each last generation window to the node catalogue. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome

open Set Metric Real
open scoped Pointwise ComplexConjugate
open Exact (scale multiplier reach chart outer)

variable {p q u r w c R a b s t l : ℝ} {e z : ℂ} {k n N j : ℕ}
    {E F : Set ℂ}
variable {f : ℝ → Set ℂ}

local notation "B" => center q l w e
local notation "d" => depth l w u t
local notation "O" => ball (origin q l w u t e) (Dome.radius l w u t)
local notation "I₀" => Ioo (1:ℝ) 2

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Time Filter
open Refined.Cell (InteriorExact ExteriorExact Dilates)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}
    {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "P" => planeNet G.net

open Exact (Both Choice Path piece)
local notation "w₀" => Fan.width k N
local notation "e₀" => Fan.point (Fan.angle k N j)
local notation "T₀" => outer q u t
local notation "R₀" => ball (origin q l w₀ u t e₀) (Dome.radius l w₀ u t)

theorem Basis.disk (h : Basis p q u w c l) (hr : r ∈ Ioc (0:ℝ) q) :
    Path u q (fun _ => ball 0 r) := by
  refine ⟨hr.1.trans_le hr.2,h.valid,h.margin,fun _ _ => isOpen_ball,
    fun _ _ => Transverse.Circles.ball _ hr.1,fun _ _ => ⟨0,mem_ball_self hr.1⟩,
    fun _ _ => ball_subset_ball hr.2,?_⟩
  intro s _ t ht hst
  exact Exact.disk (by simpa using hr.1 : ‖(0:ℂ)‖ < r) _ _
    (Exact.positive h.valid ht) (Exact.decreasing h.positive hst)

structure Chart (M : Set ℂ → VonNeumannAlgebra H) (k N : ℕ) (p q u t c l : ℝ)
    (i : Bool → ℝ) : Prop extends Mesh.Setting M k N p q u t c where
  basis : Basis p q u (Fan.width k N) c l
  cores : ∀ b : Bool, Both M (outer q u t) (ball 0 (i b))
  roots : ∀ b : Bool, Both M (outer q u t) (ball 0 (if b then q else p))
  shells : ∀ (j : ℕ) (b : Bool), InteriorExact M
    (ball (origin q l (Fan.width k N) u t (Fan.point (Fan.angle k N j))) (Dome.radius l (Fan.width k N) u t))
    (piece k p q N j true b t)

variable [TopologicalSpace.SeparableSpace H]

theorem exception (g : Lower.Source G τ V) (hd : Dilates G)
    (h : Basis p q u w₀ c l) (hk : 0 < k) :
    {t ∈ I₀ | ¬ Choice P k N p q u t}.Countable := by
  let bad (n : Fin (N+1)) (j : ℕ) (i b : Bool) :=
    {t ∈ I₀ | ¬ Both P (outer q u t) (piece k p q n.val j i b t)}
  have he (n : Fin (N+1)) (j : ℕ) (i b : Bool) : (bad n j i b).Countable := by
    have hn : u ≤ Fan.width k n.val := h.narrowest.trans
      ((Fan.width_eq k (Nat.le_of_lt_succ n.isLt)).trans_le
        (mul_le_of_le_one_right (Fan.positive hk _).le (Fan.relative_mem N n.val).2))
    exact (Exact.piece_path h.toStrip h.margin hk hn j i b).exception g hd
  have hh : (⋃ n, ⋃ j, ⋃ i, ⋃ b, bad n j i b).Countable :=
    countable_iUnion fun n => countable_iUnion fun j => countable_iUnion fun i =>
      countable_iUnion fun b => he n j i b
  refine hh.mono ?_
  rintro t ⟨ht,hn⟩
  by_contra ha
  refine hn ⟨ht,fun m h₀ j i b => by_contra fun hb => ha ?_⟩
  exact mem_iUnion.mpr ⟨⟨m,Nat.lt_succ_of_le h₀⟩,mem_iUnion.mpr ⟨j,
    mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨b,ht,hb⟩⟩⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome
end
