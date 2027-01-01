module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy.Projection

/-! The full orthogonal group acts on the primary space. Coordinate
changes transport tangents to magnetic configurations as well as
the primary vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin

open Critical Filter
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT (axis)
open Stress.Insertion.Radial
open Thermal.Infrared.Energy (spatial_flow spatial_adjoint)
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open scoped RealInnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : System Q Δ)
    {B : Stress.Tensor} {n : ℕ} {z : Config 2 n}
local notation "K₀" => Stress.magneticExtension (normalizedKernel Q)
local notation "A" => angles s.geometry.conformal s.geometry.bounded d

theorem transpose (hB : B.transpose * B = 1) : B.transpose.transpose * B.transpose = 1 := by
  rw [Matrix.transpose_transpose,mul_eq_one_comm.mp hB]

include s in
theorem preserve (hB : B.transpose * B = 1) {x : Space K₀ Δ} (hx : x ∈ Primary K₀ Δ d) :
    spatial K₀ Δ B x ∈ Primary K₀ Δ d := by
  obtain ⟨he,hl⟩ := primary_mem.mp hx
  refine primary_mem.mpr ⟨?_,?_⟩
  · intro r hr
    rw [spatial_flow s.geometry.conformal s.geometry.bounded hB hr,he r hr,map_smul]
  have hv (i : Fin 3) (a : Word) :
      ⟪spatial K₀ Δ B x,Word.P K₀ Δ i a⟫ = 0 := by
    rw [spatial_adjoint s.geometry.conformal hB,Word.P,
      spatial_translate s.geometry.conformal (transpose hB) a.label a.good]
    exact hl.translated _ (a.good.spatial (transpose hB)) _
  intro i f
  rw [P₀,lin_combine]
  simp only [combine,inner_sum,real_inner_smul_right,hv,mul_zero,Finset.sum_const_zero]

def frame (hB : B.transpose * B = 1) : Module.End ℝ (Primary K₀ Δ d) where
  toFun v := ⟨spatial K₀ Δ B v.val,preserve s hB v.property⟩
  map_add' v w := Subtype.ext (map_add _ v.val w.val)
  map_smul' c v := Subtype.ext (map_smul _ c v.val)

theorem frame_val (hB : B.transpose * B = 1) (v : Primary K₀ Δ d) :
    (frame s hB v).val = spatial K₀ Δ B v.val := rfl

theorem undo (hB : B.transpose * B = 1) (v : Primary K₀ Δ d) :
    frame s (transpose hB) (frame s hB v) = v := by
  apply Subtype.ext
  apply inner_vector_ext
  intro a
  rw [frame_val,frame_val,spatial_adjoint s.geometry.conformal (transpose hB),
    Matrix.transpose_transpose,spatial_inner s.geometry.conformal hB]

include s in
theorem tangent (hB : B.transpose * B = 1) (l : Fin n → Fin 2)
    (hz : Good z) (v : Config 2 n) :
    spatial K₀ Δ B (fderiv ℝ (state K₀ Δ l) z v) =
      fderiv ℝ (state K₀ Δ l) (B.mulVec ∘ z) (B.mulVec ∘ v) := by
  have hd := (spatial K₀ Δ B).hasFDerivAt.comp_hasDerivAt 0
    (through (state_deriv s.geometry.conformal l hz).differentiableAt v)
  have hd' := through (state_deriv s.geometry.conformal l (hz.spatial hB)).differentiableAt
    (B.mulVec ∘ v)
  have ht : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    simpa using (ray_deriv z v).continuousAt.tendsto
  refine hd.unique (hd'.congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually hz.eventually] with t hu
  dsimp only [Function.comp_apply]
  rw [spatial_state s.geometry.conformal hB l hu]
  congr 1
  funext a
  simp only [Pi.add_apply,Pi.smul_apply,Function.comp_apply,Matrix.mulVec_add,Matrix.mulVec_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin
end
