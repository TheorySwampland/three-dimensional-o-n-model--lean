module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Deviation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Cartesian

/-! On a single conformal cluster every half-turn invariant
vector strictly below two magnetic powers is stationary. Two
lowerings of an invariant state through energy three vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ p d t : ℝ} {i j : Fin 3}

variable (s : Field.Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    {ν : Collision.State} (h : Sample ν (normalizedKernel Q))
    {x y : space Q Δ}

include s h in
theorem charged (hΔ : 0 < Δ) (hp : p < 2*Δ) : Charged (normalizedKernel Q) Δ p := by
  have hk := conformal_spin s.geometry.conformal
  have heq : spin (magneticExtension (normalizedKernel Q)) = normalizedKernel Q :=
    funext fun m => funext fun l => magneticExtension_spin _ m l
  rw [heq] at hk
  intro A B P N ha hb hn he
  exact h.two_crossings hk s.geometry.pair hΔ hp ha hb hn he

include h in
theorem stationary (hΔ : 0 < Δ) (hp : p < 2*Δ)
    (hx : x ∈ Band (magneticExtension (normalizedKernel Q)) Δ p)
    (he : action s ho halfTurn x = x) :
    Eigen (magneticExtension (normalizedKernel Q)) Δ 0 x := by
  intro r hr
  rw [Real.rpow_zero,one_smul]
  apply inner_vector_ext
  intro w
  rcases Nat.even_or_odd w.length with hw | hw
  · rw [flow_symm s.geometry.conformal s.geometry.bounded hr]
    exact (sub_eq_zero.mp ((inner_sub_right ..).symm.trans
      (h.difference s.geometry (charged s h hΔ hp) hx hr w hw))).symm
  have hu : action s ho halfTurn (flow (magneticExtension (normalizedKernel Q)) Δ r x) =
      flow (magneticExtension (normalizedKernel Q)) Δ r x := by
    rw [action_flow s ho hr,he]
  rw [odd_inner s ho he w hw,odd_inner s ho hu w hw]

include h in
theorem lower_primary (hΔ : 1/2 < Δ) (hp : p ≤ 3)
    (hx : x ∈ fixedEigen s ho p) (hy : Lowers i x y) :
    y ∈ Primary (magneticExtension (normalizedKernel Q)) Δ (p-1) := by
  have he := hy.eigen s.geometry.conformal s.geometry.bounded (mem_eigen.mp hx.1)
  refine primary_mem.mpr ⟨he,fun j f => ?_⟩
  obtain ⟨z,hz,hz'⟩ := band_lowers s.geometry.conformal s.geometry.bounded he.band j
  have hf := lower_even s ho (lower_even s ho ((mem_fixed s ho).mp hx.2 halfTurn) hy) hz'
  have hE := stationary s ho h (by linarith only [hΔ]) (by linarith only [hΔ,hp]) hz hf
  rw [← hz' f,lower_zero s.geometry.conformal s.geometry.bounded hz' hE,inner_zero_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end
