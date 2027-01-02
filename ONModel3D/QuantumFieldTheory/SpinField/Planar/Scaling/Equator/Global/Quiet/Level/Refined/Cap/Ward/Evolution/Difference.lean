module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Relation

/-! The infinitesimal difference measured in the two real channels is a
single vector in the original magnetic sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution

open Critical Filter Set
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Good Eigen Primary state Regular Band raised lowered flow
  transverse_bound band_mono band_lowers band_invariant Lowers lowered_adjoint flow_symm)
open Conserved.Visibility (monochrome)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ a p : ℝ} (s : Radial.System Q Δ) (j : Vertex.Joint Q)
    {x v : space Q Δ} {U : Submodule ℝ (space Q Δ)}
    {w η : ℝ → space Q Δ}
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => space Q Δ

open Stress.Insertion.Radial (P step_state step raised_lift lift_raw shrink_raw P₀ lin_raw
  vector_eq_state)

include s in
theorem step_mem {n : ℕ} {z : QFTInfra.Foundation.Config 2 n} (hz : Good z) (i : Fin 3) :
    P K₁ Δ (fun _ : Fin n => 0) z i ∈ monochrome Q Δ := by
  let l := fun _ : Fin n => (0:Fin 2)
  have he (t : ℝ) : state K₁ Δ l (step z i t) ∈ monochrome Q Δ :=
    Conserved.Visibility.point _
  exact (Conserved.Visibility.closed Q Δ).mem_of_tendsto
    (step_state s.geometry.conformal l hz i).tendsto_slope_zero
    (Eventually.of_forall fun t => Submodule.smul_mem _ _ (Submodule.sub_mem _ (he _) (he _)))

include s in
theorem raise_mem (ha : Regular a) (i : Fin 3) (hv : v ∈ monochrome Q Δ) :
    raised K₁ Δ ha.radius i v ∈ monochrome Q Δ := by
  let L := raised K₁ Δ ha.radius i
  let V := (monochrome Q Δ).comap L.toLinearMap
  have hV : IsClosed (V : Set E) := (Conserved.Visibility.closed Q Δ).preimage L.continuous
  suffices he : monochrome Q Δ ≤ V from he hv
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hV
  rintro _ ⟨n,z,hz,rfl⟩
  let b := hz.word (fun _ => 0)
  have he : state K₁ Δ (fun _ : Fin n => 0) z = Stress.Insertion.Radial.vector K₁ Δ b :=
    (vector_eq_state K₁ Δ b).symm
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  change raised K₁ Δ ha.radius i (state K₁ Δ (fun _ : Fin n => 0) z) ∈ monochrome Q Δ
  rw [he,← lift_raw,raised_lift hc hb (transverse_bound hc hb) ha,
    shrink_raw,map_smul,P₀,lin_raw]
  exact Submodule.smul_mem _ _ (step_mem s (hz.shrink ha.radius.1 ha.radius.2) i)

def difference (R : Spacing) (ha : Regular a) (i : Fin 3) : E →L[ℝ] E :=
  raised K₁ Δ ha.radius i - Exterior.coefficient 1 R i • lowered K₁ Δ ha.radius i

include s in
theorem difference_mem (R : Spacing) (ha : Regular a) (i : Fin 3)
    (hv : v ∈ monochrome Q Δ) : difference R ha i v ∈ monochrome Q Δ :=
  Submodule.sub_mem _ (raise_mem s ha i hv)
    (Submodule.smul_mem _ _ (Compare.lower_mem s ha i hv))

theorem inner_difference (R : Spacing) (ha : Regular a) (i : Fin 3) (x v : E) :
    ⟪x,difference R ha i v⟫ = Compare.defect R ha i x v := by
  rw [difference,_root_.sub_apply,_root_.smul_apply,
    inner_sub_right,real_inner_smul_right]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
