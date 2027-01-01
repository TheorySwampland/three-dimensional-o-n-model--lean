module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Mesh
import Mathlib.Tactic.Linarith

/-! Polynomial control of the information between a disk and the
commutant of a larger disk, measured from outside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth)
open Refined.Cell (tile algebra pack)
open Refined.Transverse (Circles pack_single)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x : H} {P Q R X L : VonNeumannAlgebra H} {W : Set ℂ → VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {A N S : Set ℂ} {D : ι → Set ℂ} {p c : ℂ} {r b d : ℝ}

local notation "M₀" => planeNet G.net

variable [TopologicalSpace.SeparableSpace H]

theorem disk (m : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (p : ℂ) (hb : 0 < b) (he : b < r) :
    Budget (M₀ (ball p r)) G.vacuum (M₀ (ball p r)).commutant (M₀ (ball p b)) := by
  let d := (r-b)/2
  have hd : 0 < d := half_pos (sub_pos.mpr he)
  obtain ⟨ι,_,_,D,h,hg,hf⟩ := cover m isOpen_ball isBounded_ball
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
  have hz := partition h.partition h₁ h₂
    (mesh m hc hr hb hd (by unfold d; linarith only) h hg hf) Finset.univ
  rwa [h.full] at hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail
end
