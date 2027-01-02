module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Fit.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Price
import Mathlib.Tactic.Linarith

/-! Sixteen names per subregion suffice for all three nested strips of a single annular reading. -/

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

open Refined.Congruence (Named Catalog)
variable {r : ℝ} {Y : H →L[ℂ] H} {L : Set (ℂ × ℝ)}
    {S X₀ X₁ : Finset (Finset ι)}

local notation "J" => index (envelope u) D

theorem Program.four (h : Program M Ω (3*16) C a) (hC : 0 ≤ C)
    (w : Measurement M (Y Ω) Ω u d E T D f) (h₀ : M T ≤ B)
    (h₁ : ∀ z ∈ closure T, ‖z‖ ≤ 3) (h₂ : ∀ z ∈ closure T, M (ball z (100*a)) ≤ B)
    (k : Catalog a 12 L) (hd : a ≤ d)
    (hr : 1 ≤ r) (hy : Y ∈ B.commutant) (hn : ‖Y‖ ≤ Real.exp r) (hx : ‖Y Ω‖ = 1)
    (hs : Named (envelope u) D L 16 S) (hx₀ : Named (envelope u) D L 16 X₀)
    (hx₁ : Named (envelope u) D L 16 X₁)
    (hc : Cut (wide u d D) (· ⊆ J T) S X₀ X₁) :
    |Valuation.four f S X₀ X₁| ≤ 2*(amount C a+8)*r^31 := by
  obtain ⟨N,hu,hu'⟩ := hs
  obtain ⟨A,hv,hv'⟩ := hx₀
  obtain ⟨P,hw,hw'⟩ := hx₁
  obtain ⟨K,hK⟩ := k.supports hu' hv' hw'
  have hj := (hu.union hv).union hw
  have hm := hj.extend w.chart isClosed_closure
    (fun _ hi => (w.belt.piece (hc.valid hi)).trans subset_closure)
  have hi : A ⊆ closure T := (subset_union_right.trans subset_union_left).trans hm
  have ht : Packet.Shape K a N A P := by
    refine ⟨hu.resolves.opened,hv.resolves.opened,hw.resolves.opened,
      isBounded_ball.subset hu.resolves.inside,isBounded_ball.subset hv.resolves.inside,
      isBounded_ball.subset hw.resolves.inside,hu.disjoint hv w.chart hc.left,
      hu.disjoint hw w.chart hc.right,
      (subset_union_left.trans subset_union_left).trans hK.covers,
      (subset_union_right.trans subset_union_left).trans hK.covers,?_⟩
    intro z hz v hp
    have he : 3*(d/8) ≤ dist z v := hv.far hw w.chart hc.apart z hz v hp
    linarith only [hd,he]
  have hg := h hK ht (fun z hz => h₁ z (hi hz)) (fun z hz => h₂ z (hi hz))
  rw [← hu.eq w.chart,← hw.eq w.chart,← hv.eq w.chart] at hg
  exact pair w.tested.base ((w.belt.algebra_eq w.chart).trans_le h₀) hc hg
    (nonnegative hC _) hr hy hn hx w.tested

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Fit
end
