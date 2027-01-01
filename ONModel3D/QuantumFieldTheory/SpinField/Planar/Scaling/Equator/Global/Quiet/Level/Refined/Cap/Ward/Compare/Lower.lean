module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Descendant.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Core

/-! Compressed lowering preserves both the magnetic sector and the
energy cutoff. The sector argument differentiates only whole words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Compare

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

open Stress.Insertion.Radial (twist_state twist multiplier lowered_lift lift_raw raw shrink_raw
  K₀ lin_raw vector_eq_state Word K)

include s in
theorem lower_band (ha : Regular a) (i : Fin 3) (hv : v ∈ Band K₁ Δ p) :
    lowered K₁ Δ ha.radius i v ∈ Band K₁ Δ p := by
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  have h : Lowers i (flow K₁ Δ a v) (lowered K₁ Δ ha.radius i v) :=
    fun f => lowered_adjoint hc hb (transverse_bound hc hb) ha i f v
  obtain ⟨y,hy,he⟩ := band_lowers hc hb (band_invariant hc hb ha.radius p _ hv) i
  rw [h.unique he]
  exact band_mono (sub_le_self p zero_le_one) hy

include s in
theorem twist_mem {n : ℕ} {z : QFTInfra.Foundation.Config 2 n} (hz : Good z) (i : Fin 3) :
    K K₁ Δ (fun _ : Fin n => 0) z i ∈ monochrome Q Δ := by
  let l : Fin n → Fin 2 := fun _ => 0
  have he (t : ℝ) : multiplier Δ z i t • state K₁ Δ l (Stress.Insertion.Radial.twist z i t) ∈ monochrome Q Δ :=
    Submodule.smul_mem _ _ (Conserved.Visibility.point _)
  exact (Conserved.Visibility.closed Q Δ).mem_of_tendsto
    (twist_state s.geometry.conformal l hz i).tendsto_slope_zero
    (Eventually.of_forall fun t => Submodule.smul_mem _ _ (Submodule.sub_mem _ (he _) (he _)))

include s in
theorem lower_mem (ha : Regular a) (i : Fin 3) (hv : v ∈ monochrome Q Δ) :
    lowered K₁ Δ ha.radius i v ∈ monochrome Q Δ := by
  let L := lowered K₁ Δ ha.radius i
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
  change lowered K₁ Δ ha.radius i (state K₁ Δ (fun _ : Fin n => 0) z) ∈ monochrome Q Δ
  rw [he,← lift_raw,lowered_lift hc hb (transverse_bound hc hb) ha,
    shrink_raw,map_smul,K₀,lin_raw]
  exact Submodule.smul_mem _ _ (twist_mem s (hz.shrink ha.radius.1 ha.radius.2) i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Compare
end
