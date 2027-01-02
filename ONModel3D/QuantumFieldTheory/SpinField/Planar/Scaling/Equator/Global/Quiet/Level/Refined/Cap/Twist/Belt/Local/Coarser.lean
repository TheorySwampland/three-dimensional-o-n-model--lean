module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Local.Fixture
import Mathlib.Tactic.Linarith

/-! The same restricted primitive remains valid at a slightly coarser spacing. Fineness and geometric separation change in complementary directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Local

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

theorem coarser (w : Measurement M x Ω u a E₀ T₀ D f)
    (h : Pair M u c b δ i o) (hs : 2*a ≤ δ)
    (hd : d ∈ Icc a (2*a)) (hr : Section.Radials (envelope u) D d) :
    Measurement M x Ω u d E₀ T₀ D f := by
  have hp := w.step.trans_le hd.1
  refine ⟨⟨w.chart,w.ratio,hp,by linarith only [h.small,hd.2,hs],?_,hr,
    w.disk,w.belt,?_,?_,w.support⟩,w.circles,?_⟩
  · exact fun j z hz y hy => (w.fine j z hz y hy).trans (by linarith only [hd.1])
  · exact Cap.Margin.annulus c (by linarith only [hd.2,hs,h.left.1,h.step])
      (by linarith only [hd.2,hs,h.right.1,h.step])
  · refine ⟨w.tested.base,w.tested.unit,fun e => w.tested.reads
      ⟨e.valid,e.left,e.right,fun l hl j hj => ?_⟩⟩
    have he := e.apart _ hl _ hj
    exact ⟨he.1,fun z hz y hy =>
      lt_of_le_of_lt (by linarith only [hd.1]) (he.2 z hz y hy)⟩
  exact fun j z hz y hy => (w.tiles j z hz y hy).trans (by linarith only [hd.1])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Local
end
