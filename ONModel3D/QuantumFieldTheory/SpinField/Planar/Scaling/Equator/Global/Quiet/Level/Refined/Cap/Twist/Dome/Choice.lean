module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Dome.Chart
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Fix one admissible aperture parameter. All ordinary charts,
all four entries at every node, and all the terminal annuli then
satisfy their required relative commutant identities together. -/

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

variable [TopologicalSpace.SeparableSpace H]

theorem choose (g : Lower.Source G τ V) (hd : Dilates G)
    (h : Basis p q u w₀ c l) (hk : 0 < k) (hc : c ≤ 1/16) (hh : Fan.Height k N c u)
    {i : Bool → ℝ} (hi : ∀ b, i b ∈ Ioc (0:ℝ) q) :
    ∃ t, Chart P k N p q u t c l i := by
  have hr (b : Bool) : (if b then q else p) ∈ Ioc (0:ℝ) q := by
    cases b
    · exact ⟨h.toStrip.core,h.order⟩
    exact ⟨h.toStrip.core.trans_le h.order,le_rfl⟩
  have hm := exception g hd h hk
  have hi' := countable_iUnion fun b => (h.disk (hi b)).exception g hd
  have hr' := countable_iUnion fun b => (h.disk (hr b)).exception g hd
  have he := countable_iUnion fun (j : ℕ) => countable_iUnion fun (b : Bool) =>
    h.exception (Fan.unit (Fan.angle k N j))
      (Exact.piece_path h.toStrip h.margin hk h.narrowest j true b) g hd
  obtain ⟨t,ht,hl,hu⟩ := (((hm.union hi').union (hr'.union he)).dense_compl ℝ).exists_between
    (one_lt_two : (1:ℝ) < 2)
  have ht' : t ∈ I₀ := ⟨hl,hu⟩
  exact ⟨t,⟨by_contra fun hn => ht (.inl (.inl ⟨ht',hn⟩)),
    h.toStrip,h.margin,hk,hc,hh⟩,h,
    fun b => by_contra fun hn => ht (.inl (.inr (mem_iUnion.mpr ⟨b,ht',hn⟩))),
    fun b => by_contra fun hn => ht (.inr (.inl (mem_iUnion.mpr ⟨b,ht',hn⟩))),
    fun j b => by_contra fun hn => ht (.inr (.inr (mem_iUnion.mpr ⟨j,
      mem_iUnion.mpr ⟨b,ht',hn⟩⟩)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome
end
