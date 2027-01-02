module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Cost.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Fit.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Local.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Atlas.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every admissible annulus with its two cuts has an explicit auxiliary reading price for either observing algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Cost

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth fee Polynomial Affine)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open Refined.Surface (State)
open Cap.Window (Measurement Fixture ring)
open Cap.Passage (Stream)
open Cap.Local (ray ray_unit ray_spec)
open scoped InnerProductSpace ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z v : H} {X : ℕ → H} {G : Ground H} {B : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {M : Set ℂ → VonNeumannAlgebra H} {E T : Set ℂ}
    {s u a b d δ i o C t : ℝ} {c : ℂ} {D : ι → Set ℂ}
    {f g : Finset (Finset ι) → ℝ}

local notation "W" => placed (planeNet G.net) s
local notation "E₀" => ball c b
local notation "T₀" => ring c i o

open Refined.Congruence (Catalog source Drawn Named)
open Atlas (borders)
variable {r : ℝ} {Y : H →L[ℂ] H}

theorem edge (h : Fit.Program M Ω (3*16) C a) (hC : 0 ≤ C)
    (hp : Pair M u c b δ i o) (hs : 64*δ ≤ 1) (ha : 0 < a) (hd : a ≤ d)
    (w : Measurement M (Y Ω) Ω u d E₀ T₀ D f)
    (hi : Resolves (envelope u) D (ball c i)) (ho : Resolves (envelope u) D (ball c o))
    (hw : Local.Room M T₀ B a) (k : Catalog a 12 (source (borders u c b i o) d))
    (hr : 1 ≤ r) (hy : Y ∈ B.commutant) (hn : ‖Y‖ ≤ Real.exp r) (hx : ‖Y Ω‖ = 1) :
    |Window.read u d E₀ D f| ≤ coefficient C * (1/a)^35 * r^31 := by
  let L := source (borders u c b i o) d
  have hv : Drawn L 1 (envelope u) :=
    Fit.drawn (Cell.chart_pos w.ratio) (.inl (by simp [borders]))
  have he : Drawn L 1 E₀ :=
    Fit.drawn hp.target.positive (.inl (by simp [borders]))
  have h₀ : Named (envelope u) D L 1 (index (envelope u) D (ball c i)) :=
    ⟨_,Section.mark hi,Fit.drawn hp.cuts.pos (.inl (by simp [borders]))⟩
  have h₁ : Named (envelope u) D L 1 (index (envelope u) D (ball c o)) :=
    ⟨_,Section.mark ho,Fit.drawn (hp.target.positive.trans hp.cuts.upper)
      (.inl (by simp [borders]))⟩
  have ht : Named (envelope u) D L 2 (index (envelope u) D T₀) := by
    rw [ring,Cell.index_sdiff hi]
    exact h₁.remove h₀
  have hb : ∀ z ∈ closure T₀, ‖z‖ ≤ 3 := by
    intro z hz
    rw [← dist_zero_right]
    linarith only [dist_triangle z c 0,(Local.sides hp hz).2,Atlas.bounds hp hs]
  exact (h.read hC w hw.base hb hw.around k hd hr hy hn hx hv he ht subset_union_right).trans
    (price hC w.ratio ha (by linarith only [w.small,hd]) hd hr D)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Cost
end
