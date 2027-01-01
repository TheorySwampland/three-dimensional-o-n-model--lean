module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Descendant.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy.Projection

/-! The exact energy projection preserves a closed sector reducing heat.
No invariance under the raising operators is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Descendant

open Critical Filter
open Stress.Insertion.Radial
open Stress.Multiple.Expansion (modes)
open Thermal.Infrared.Energy (tendsto_flow cut_mem)
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open scoped RealInnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ p d r : ℝ} (s : System Q Δ)
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => Space K₁ Δ
variable {x y z : Space (Stress.magneticExtension (normalizedKernel Q)) Δ}
open Selection.Letter.Packet.Field.Annulus.Symmetry (eigen mem_eigen eigen_finite)
open Thermal.Infrared.Energy (commute_projection)
open Thermal.Reheat.Axis.Scalar.Curl (raised_eigen)
variable {U : Submodule ℝ (Space (Stress.magneticExtension (normalizedKernel Q)) Δ)}
    {w : ℝ → Space (Stress.magneticExtension (normalizedKernel Q)) Δ}

def Heat (U : Submodule ℝ E) : Prop :=
  IsClosed (U : Set E) ∧ ∀ r, UnitRadius r → ∀ x ∈ U, flow K₁ Δ r x ∈ U

theorem part_mem (h : Heat U) (hx : x ∈ U) (d : ℝ) : part s d x ∈ U := by
  let _ := eigen_finite s d
  let _ : CompleteSpace U := h.1.completeSpace_coe
  have hh (t : ℝ) (ht : UnitRadius t) (v : E) :
      flow K₁ Δ t (U.starProjection v) = U.starProjection (flow K₁ Δ t v) :=
    (commute_projection _ _ (flow_symm s.geometry.conformal s.geometry.bounded ht)
      (h.2 t ht) (h.2 t ht) v).symm
  have he (v : E) (hv : v ∈ eigen Q Δ d) : U.starProjection v ∈ eigen Q Δ d := by
    intro t ht
    rw [hh t ht,(mem_eigen.mp hv) t ht,map_smul]
  have hc := commute_projection (W := eigen Q Δ d) _ _
    U.inner_starProjection_left_eq_right he he x
  rw [Submodule.starProjection_eq_self_iff.mpr hx] at hc
  exact Submodule.starProjection_eq_self_iff.mp hc.symm

def PrimaryZero (U : Submodule ℝ E) (w : ℝ → E) : Prop :=
  ∀ t d, ∀ v : Primary K₁ Δ d, v.val ∈ U → ⟪w t,v.val⟫ = 0

def Vanishes (w : ℝ → E) (p : ℝ) : Prop :=
  ∀ t, ∀ z ∈ Band K₁ Δ p, ⟪w t,z⟫ = 0

def Ascends (w : ℝ → E) (hr : Regular r) : Prop :=
  ∀ p, Vanishes w p →
    ∀ i : Fin 3, ∀ t, ∀ z ∈ Band K₁ Δ p, ⟪w t,raised K₁ Δ hr.radius i z⟫ = 0

include s in
theorem advance (h : Heat U) (hw : ∀ t, w t ∈ U) (hz : PrimaryZero U w)
    (hr : Regular r) (ha : Ascends w hr) (hp : Vanishes w p) : Vanishes w (p+1) := by
  intro t z hzt
  refine on_band s ?_ hzt
  intro d hd v hv
  have he := part_eigen s d (w t)
  have hl := part_lowest s hr (sub_le_iff_le_add.mpr hd.2)
    (fun i => ha p hp i t)
  have h₀ := hz t d ⟨_,primary_mem.mpr ⟨he,hl⟩⟩ (part_mem s h (hw t) d)
  change ⟪w t,part s d (w t)⟫ = 0 at h₀
  rw [← part_read s he] at h₀
  rw [← part_read s hv,inner_self_eq_zero.mp h₀,inner_zero_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Descendant
end
