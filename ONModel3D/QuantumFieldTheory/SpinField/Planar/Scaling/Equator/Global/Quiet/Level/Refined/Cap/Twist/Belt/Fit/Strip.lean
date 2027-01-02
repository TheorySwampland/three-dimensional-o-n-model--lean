module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Fit.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Plate.Edge
import Mathlib.Tactic.Positivity

/-! Pay for nested strip energies directly. The estimate uses no count of arbitrary subsets of the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Fit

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

open Refined.Congruence (Named Catalog Drawn Layers Lines)
open Refined.Boundary (paid Paid band_subset nearby factor)
open Refined.Valuation (Grid Strips)
open Refined.Refinement (gap_x gap_y gap_z)
variable {r : ℝ} {Y : H →L[ℂ] H} {L : Set (ℂ × ℝ)}
    {S X₀ X₁ : Finset (Finset ι)} {p : Grid (Finset ι)} {m : Strips (Finset ι)} {n : ℕ}

local notation "J" => index (envelope u) D
local notation "A" => 2*(amount C a+8)*r^31

namespace Program

variable (h : Program M Ω (3*16) C a) (hC : 0 ≤ C)
    (w : Measurement M (Y Ω) Ω u d E T D f) (h₀ : M T ≤ B)
    (h₁ : ∀ z ∈ closure T, ‖z‖ ≤ 3) (h₂ : ∀ z ∈ closure T, M (ball z (100*a)) ≤ B)
    (k : Catalog a 12 L) (hd : a ≤ d)
    (hr : 1 ≤ r) (hy : Y ∈ B.commutant) (hn : ‖Y‖ ≤ Real.exp r) (hx : ‖Y Ω‖ = 1)
include h hC w h₀ h₁ h₂ k hd hr hy hn hx

theorem strip (hs : Named (envelope u) D L n S) (hi : S ⊆ J T) (hm : n ≤ 12)
    (hc : m.gap (wide u d D)) (hl : Layers (envelope u) D L 2 m) :
    paid m S f A := by
  intro j
  exact h.four hC w h₀ h₁ h₂ k hd hr hy hn hx ((hs.level hl j).more (by omega))
    ((hs.below hl j).more (by omega)) ((hs.level hl (j+1)).more (by omega))
    (m.cut j hc (ok := (· ⊆ J T)) (fun h₁ h₂ => h₂.trans h₁) hi)

theorem paid_all (hs : Named (envelope u) D L 4 S) (hi : S ⊆ J T)
    (hg : ∀ i j, p.separated i j → wide u d D i j) (hl : Lines (envelope u) D L 2 p) :
    Paid p S f A :=
  ⟨h.strip hC w h₀ h₁ h₂ k hd hr hy hn hx hs hi (by decide) (gap_x p hg) hl.x,
    fun e => h.strip hC w h₀ h₁ h₂ k hd hr hy hn hx (hs.banded hl.x e)
      ((band_subset ..).trans hi) (by decide) (gap_y p hg) hl.y,
    fun e e' => h.strip hC w h₀ h₁ h₂ k hd hr hy hn hx ((hs.banded hl.x e).banded hl.y e')
      (((band_subset ..).trans (band_subset ..)).trans hi) (by decide) (gap_z p hg) hl.z⟩

theorem energy (hs : Named (envelope u) D L 2 S) (ht : Named (envelope u) D L 2 (J T))
    (hg : ∀ i j, p.separated i j → wide u d D i j) (hl : Lines (envelope u) D L 2 p) :
    |p.energy f S| ≤ factor (Plate.width p) * A := by
  have hw := h.paid_all hC w h₀ h₁ h₂ k hd hr hy hn hx (hs.inter ht)
    Finset.inter_subset_right hg hl
  have hp := nonnegative hC a
  rw [← w.support.energy p S]
  refine hw.bound (c := (0,0,0)) ?_ (by positivity)
  intro i _
  have hx := p.x.bounded i
  have hy := p.y.bounded i
  have hz := p.z.bounded i
  simp only [nearby,Plate.width]
  omega

end Program

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Fit
end
