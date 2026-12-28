module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Side

/-! # Split the block information into a subcell loss and two shell terms -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open scoped ENNReal Classical

open Pulse Block

variable {I : Type} [Fintype I] {C : I → Finset Site} {A B : Finset I}
    {ν : Grid.Law} {c v : Site} {L : ℕ} {M d : ℝ}
    {w : I → ℝ} {Y : Bool → Ramp.Panel} (h : Test ν M d c L v C A B w Y)

omit [Fintype I] in
private theorem point_depends {S : Finset Site} (hc : ∀ i ∈ A, C i ⊆ S)
    (p : Row C A × Fin 2) : DependsOn (point C A w p) (S : Set Site) := by
  intro σ τ he
  unfold point pointReading site
  rw [he _ (hc _ p.1.1.property p.1.2.property)]

omit [Fintype I] in
private theorem both_eq (C : I → Finset Site) (A B : Finset I) (w : I → ℝ)
    (σ : SpinConfiguration 2) :
    Posterior.Precision.signal (both C A B w) σ =
      Sum.elim (Posterior.Precision.signal (point C A w) σ)
        (Posterior.Precision.signal (point C B w) σ) ∘ Equiv.sumProdDistrib _ _ _ := by
  funext p
  rcases p with ⟨p|p,a⟩ <;> rfl

include h

theorem Test.split_info (hd : d ≤ 1) {J : Finset Site} (hJ : J ∈ pinsets v)
    (hs : ∀ u, Measurable (signal C w u)) :
    information c L (signal C w) hs v J ≤
      ENNReal.ofReal (difference (law (center c L v) (5*width L)) (region c L J)
        (both C A B w) (point C A w) (matrix C A) / 2) +
      Band.info ν c L v J false (Y false) + Band.info ν c L v J true (Y true) := by


  let μ := law (center c L v) (5*width L)
  have hx : ∀ i, Continuous (point C A w i) := continuous_pointReading _ _
  have hy : ∀ i, Continuous (point C B w i) := continuous_pointReading _ _
  have hg : ∀ i, Measurable (both C A B w i) :=
    fun i => (continuous_pointReading _ _ i).measurable
  have hp := private_bound μ (region c L J) (tile c L v) (Block.ring c L v)
    (centralBox c L v) (distantBox c L v) (T := signal C w) hg hx hy
    (point_depends h.inner) (point_depends h.outer) (Cell.ring_distant c L v)
    (matrix C A) (matrix C B) (off_diagonal C A) (off_diagonal C B)
    (diagonal_le C A) (diagonal_le C B) (orthogonal C h.separate)
    (Equiv.sumProdDistrib _ _ _) (both_eq C A B w) (joined_eq C w h.split h.separate)
  rw [information_eq c L (signal C w) hs v J (h.local_signal hd) hJ]
  exact hp.trans (add_le_add (add_le_add le_rfl (h.inner_info hJ)) (h.outer_info hJ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White
end
