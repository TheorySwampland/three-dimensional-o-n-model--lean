module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Local.Test
import Mathlib.Tactic.Linarith

/-! Every ball used to test the annulus is contained in the exterior envelope and is disjoint from the interior disk, with room for both dyadic scales. -/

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

variable {r : ℝ}

structure Room (M : Set ℂ → VonNeumannAlgebra H) (T : Set ℂ)
    (B : VonNeumannAlgebra H) (a : ℝ) : Prop where
  base : M T ≤ B
  around : ∀ p ∈ closure T, M (ball p (100*a)) ≤ B

theorem Room.balls (h : Room M T B a) (m : Seamless M) (ha : 0 < a) :
    ∀ p ∈ T, M (ball p (2*(a/8))) ≤ B :=
  fun p hp => (m.planar.isotone (ball_subset_ball
    (by linarith only [ha] : 2*(a/8) ≤ 100*a))).trans (h.around p (subset_closure hp))

theorem sides (_hp : Pair M u c b δ i o) {z : ℂ} (hz : z ∈ closure T₀) :
    i ≤ dist z c ∧ dist z c ≤ o := by
  have h : T₀ ⊆ (ball c i)ᶜ := fun _ hw h => hw.2 (subset_closure h)
  exact ⟨le_of_not_gt fun he => closure_minimal h isOpen_ball.isClosed_compl hz (mem_ball.mpr he),
    mem_closedBall.mp (closure_ball_subset_closedBall (closure_mono sdiff_subset hz))⟩

theorem room (m : Seamless M) (hp : Pair M u c b δ i o)
    (hr : r ∈ Ioo (0:ℝ) 1) (hδ : 128*δ ≤ b-b*r) (ha : 4*a ≤ δ) :
    Room M T₀ (M (ball c (b/r))) a ∧ Room M T₀ (M (ball c (b*r))).commutant a := by
  have hh : 128*δ ≤ b/r-b := by
    rw [le_sub_iff_add_le,le_div_iff₀ hr.1]
    nlinarith only [hδ,mul_nonneg (sub_nonneg.mpr hr.2.le) hp.step.le]
  have hi (z : ℂ) (hz : z ∈ closure T₀) : dist z c < b/r :=
    by linarith only [(sides hp hz).2,hp.right.2,hh,hp.step]
  have ho (z : ℂ) (hz : z ∈ closure T₀) : b*r < dist z c :=
    by linarith only [(sides hp hz).1,hp.left.2,hδ,hp.step]
  constructor
  · refine ⟨m.planar.isotone (fun z hz => mem_ball.mpr (hi z (subset_closure hz))),fun p h => ?_⟩
    apply m.planar.isotone
    exact fun z hz => mem_ball.mpr (by linarith only [mem_ball.mp hz,dist_triangle z p c,
      (sides hp h).2,ha,hh,hp.right.2,hp.step])
  refine ⟨m.planar.locality (disjoint_left.mpr fun z hz h =>
    (ho z (subset_closure hz)).not_ge (mem_ball.mp h).le),fun p h => ?_⟩
  apply m.planar.locality
  exact disjoint_left.mpr fun z hz h' => by
    linarith only [mem_ball.mp hz,mem_ball.mp h',dist_triangle_left p c z,
      (sides hp h).1,ha,hδ,hp.left.2,hp.step]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Local
end
