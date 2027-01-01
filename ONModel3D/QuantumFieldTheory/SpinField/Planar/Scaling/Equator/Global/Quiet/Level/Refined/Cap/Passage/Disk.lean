module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Dyadic.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A disk paired with the full exterior has continuous mutual information
on a uniformly preparable stream. -/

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

variable [TopologicalSpace.SeparableSpace H]
    {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {N S T V : Set ℂ} {c p : ℂ} {b d r : ℝ}
local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

theorem mesh (m : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (hb : 0 < b) (hd : 0 < d) (he : b+2*d ≤ r)
    (h : Cell.Chart M₀ (ball p b) D) (hg : ∀ i, Circles (frontier (D i)))
    (hf : Cell.Fine (tile (ball p b) D) (d/4))
    (hv : Stream (M₀ (ball p r)) G.vacuum X x C)
    (ha : Approximable (M₀ (ball p r)).commutant)
    (U : Finset (Finset ι)) (i : Finset ι) (hi : i ∉ U) :
    let A := algebra M₀ (ball p b) D
    Charge (A U) (join (A U) (M₀ (ball p r)).commutant) (A {i}) X x := by
  dsimp only
  rcases (tile (ball p b) D i).eq_empty_or_nonempty with hu|⟨c,hh⟩
  · have h₁ : algebra M₀ (ball p b) D {i} = M₀ ∅ := by rw [algebra,pack_single,hu]
    rw [h₁]
    have h₃ := m.planar.locality (show Disjoint (∅ : Set ℂ) ∅ from disjoint_bot_left)
    have h₄ : Apart (M₀ ∅) (M₀ (ball p r)).commutant :=
      (show Apart (M₀ (ball p r)).commutant (M₀ ∅) from anti (m.planar.isotone (empty_subset _))).symm
    have h₅ : Apart (M₀ ∅) (algebra M₀ (ball p b) D U) := m.planar.locality disjoint_bot_left
    exact Charge.scalar hv h₃ (h₅.symm.join_left h₄.symm).symm
  have h₁ : ball c (2*d) ⊆ ball p r := fun z hz => mem_ball.mpr
    (by linarith only [mem_ball.mp hz,mem_ball.mp hh.1,dist_triangle z c p,he])
  have h₂ := Cell.pieces h.open_base h.bounded h.opened
  have h₃ := Transverse.pack_disjoint h hi
  obtain ⟨ht,hw⟩ := Transverse.from_chart h (Circles.ball p hb) hg U c hd
  have hp := h.partition.matrix U
  have hq : Apart (algebra M₀ (ball p b) D U) (M₀ (ball p r)).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    apply m.planar.isotone
    intro z hz
    obtain ⟨_,_,hi⟩ := Cell.mem_pack.mp hz
    exact ball_subset_ball (by linarith only [he,hd] : b ≤ r) hi.1
  rw [← ht] at hp hq
  rw [← ht,show algebra M₀ (ball p b) D {i} = M₀ (tile (ball p b) D i) by rw [algebra,pack_single]]
  exact slit m hc hr isOpen_interior (h₂.opened i)
    (fun _ hz => mem_closedBall.mpr (hf _ _ hz _ hh)) hd
    ((h₃.closure_left (h₂.opened i)).mono_left interior_subset) hw
    (by linarith only [hb,hd,he]) h₁
    (anti (m.planar.isotone ((ball_subset_ball (by linarith only [hd] : d ≤ 2*d)).trans h₁))) hp ha hq hv

theorem disk (m : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (p : ℂ) (hb : 0 < b) (he : b < r) (hv : Stream (M₀ (ball p r)) G.vacuum X x C) :
    Information (M₀ (ball p r)).commutant (M₀ (ball p b)) X x := by
  let d := (r-b)/2
  have hd : 0 < d := half_pos (sub_pos.mpr he)
  obtain ⟨ι,_,_,D,h,hg,hf⟩ := Rail.cover m isOpen_ball isBounded_ball
    (Circles.ball p hb) (div_pos hd (by norm_num : (0:ℝ)<4))
  have h₁ : Approximable (M₀ (ball p r)).commutant := by
    rw [Read.Price.disk m hc _ (hb.trans he)]
    exact Strong.Opening.open_matrix m.planar
      (UniqueCFT.Entropy.Isolated.planeNet_openLimit G.net) isClosed_closedBall.isOpen_compl
  have h₂ (U) : Apart (M₀ (ball p r)).commutant (algebra M₀ (ball p b) D U) := by
    apply anti
    apply m.planar.isotone
    intro z hz
    obtain ⟨_,_,hi⟩ := Cell.mem_pack.mp hz
    exact ball_subset_ball he.le hi.1
  have hz := partition hv h.partition h₁ h₂
    (mesh m hc hr hb hd (by unfold d; linarith only) h hg hf hv h₁) Finset.univ
  rwa [h.full] at hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage
end
