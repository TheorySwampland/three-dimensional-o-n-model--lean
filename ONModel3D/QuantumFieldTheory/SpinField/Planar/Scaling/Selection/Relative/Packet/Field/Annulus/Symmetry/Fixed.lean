module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen

/-! Average over the signed spatial and internal permutations
together. The average preserves all inner products with invariant
states and commutes with every radial contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry

open Critical MeasureTheory Filter Stress
open QFTInfra.Foundation (Point Config)
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ}

open Stress.Insertion.Radial (Band UnitRadius flow Eigen)
variable (s : Field.Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))

def fixed : Submodule ℝ (space Q Δ) where
  carrier := {v | ∀ g, action s ho g v = v}
  zero_mem' g := map_zero _
  add_mem' hu hv g := by rw [map_add,hu g,hv g]
  smul_mem' r v hv g := by rw [map_smul,hv g]

theorem mem_fixed {v : space Q Δ} :
    v ∈ fixed s ho ↔ ∀ g, action s ho g v = v := Iff.rfl

theorem fixed_closed : IsClosed (fixed s ho : Set (space Q Δ)) := by
  have he : (fixed s ho : Set (space Q Δ)) = ⋂ g, {v | action s ho g v = v} :=
    Set.ext fun v => by rw [Set.mem_iInter]; exact mem_fixed s ho
  rw [he]
  exact isClosed_iInter fun g => isClosed_eq (action s ho g).continuous continuous_id

def average : space Q Δ →L[ℝ] space Q Δ :=
  (Fintype.card Group3:ℝ)⁻¹ • ∑ g, (action s ho g).toContinuousLinearEquiv.toContinuousLinearMap

theorem average_apply (v : space Q Δ) :
    average s ho v = (Fintype.card Group3:ℝ)⁻¹ • ∑ g, action s ho g v := by
  rw [average,smul_apply,sum_apply]
  rfl

theorem average_mem (v : space Q Δ) : average s ho v ∈ fixed s ho := by
  intro g
  rw [average_apply,map_smul,map_sum]
  refine congrArg ((Fintype.card Group3:ℝ)⁻¹ • ·)
    (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u => ?_)
  change _ = action s ho (g*u) v
  rw [map_mul]
  rfl

theorem average_fixed {v : space Q Δ} (hv : v ∈ fixed s ho) : average s ho v = v := by
  rw [average_apply]
  simp only [(mem_fixed s ho).mp hv,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity : (Fintype.card Group3:ℝ) ≠ 0)]

theorem inner_average (v : space Q Δ) {w : space Q Δ} (hw : w ∈ fixed s ho) :
    ⟪average s ho v,w⟫ = ⟪v,w⟫ := by
  have he (g : Group3) : ⟪action s ho g v,w⟫ = ⟪v,w⟫ := by
    have h := (action s ho g).inner_map_map v w
    rwa [(mem_fixed s ho).mp hw g] at h
  rw [average_apply,real_inner_smul_left,sum_inner]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (Fintype.card Group3:ℝ) ≠ 0)]

theorem average_flow {t : ℝ} (ht : UnitRadius t) (v : space Q Δ) :
    average s ho (flow (magneticExtension (normalizedKernel Q)) Δ t v) =
      flow (magneticExtension (normalizedKernel Q)) Δ t (average s ho v) := by
  simp only [average_apply,map_smul,map_sum,action_flow s ho ht]

theorem flow_fixed {t : ℝ} (ht : UnitRadius t) {v : space Q Δ} (hv : v ∈ fixed s ho) :
    flow (magneticExtension (normalizedKernel Q)) Δ t v ∈ fixed s ho := by
  intro g
  rw [action_flow s ho ht,(mem_fixed s ho).mp hv g]

theorem read_average {r : Spacing} {H : Field 2 → ℝ} (h : Local r H) :
    h.scalar.read s = average s ho (h.read s) := by
  rw [h.read_scalar s ho,average_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry
end
