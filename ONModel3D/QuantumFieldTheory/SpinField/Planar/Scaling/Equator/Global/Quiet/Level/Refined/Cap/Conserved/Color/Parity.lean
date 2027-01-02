module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Color.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Panel
import Mathlib.Tactic.FinCases

/-! The single-colour space and either central inversion parity are stable under every orthogonal motion. Thus every entry of the axial panel inherits its source constraints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Color

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension magneticExtension_spin)
open Stress.Geometry
open Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel normalizedLaw)
open Selection.Network.Flow (Spectrum)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Letter.Packet.Field.Annulus.Symmetry (Internal factor factor_append kernel_sign)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} {m i : Fin 2} {n k : ℕ}
    {x : Point 2} {y : Config 2 n} (s : System Q Δ) (h : Spectrum Q Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)


open Ward.Spin (Rotations stable slice)

def parity (Q : FieldLaw 2) (Δ ε : ℝ) :=
  Module.End.eigenspace (spatial (magneticExtension (normalizedKernel Q)) Δ (-1)).toLinearMap ε

theorem mem_parity {ε : ℝ} {u : Space G₀ Δ} :
    u ∈ parity Q Δ ε ↔ spatial G₀ Δ (-1) u = ε • u :=
  Module.End.mem_eigenspace_iff

include s in
theorem commutes {B : Tensor} (hB : B.transpose * B = 1) (v : Space G₀ Δ) :
    spatial G₀ Δ (-1) (spatial G₀ Δ B v) = spatial G₀ Δ B (spatial G₀ Δ (-1) v) := by
  have hc := s.geometry.conformal
  have h : (-1:Tensor).transpose * (-1) = 1 := by simp
  have he : (spatial G₀ Δ (-1)).comp (spatial G₀ Δ B) =
      (spatial G₀ Δ B).comp (spatial G₀ Δ (-1)) := by
    apply clm_ext_vector
    intro a
    rw [vector_eq_state,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      spatial_state hc hB _ a.good,spatial_state hc h _ (a.good.spatial hB),
      spatial_state hc h _ a.good,spatial_state hc hB _ (a.good.spatial h)]
    simp only [Function.comp_def,Matrix.neg_mulVec,Matrix.one_mulVec,Matrix.mulVec_neg]
  exact DFunLike.congr_fun he v

include s in
theorem stable_parity (ε : ℝ) : Rotations (parity Q Δ ε) := by
  intro B hB v hv
  rw [mem_parity,commutes s hB,mem_parity.mp hv,map_smul]

theorem entries (W : Submodule ℝ (Space G₀ Δ)) (hw : Rotations W)
    {v : Primary G₀ Δ d} (hv : v.val ∈ W) (q : ℝ) (i j : Fin 3) :
    (panel (angles s.geometry.conformal s.geometry.bounded d) q v i j).val ∈ W := by
  let Y := slice W d
  let A := angles s.geometry.conformal s.geometry.bounded d
  have hx := (stable s hw d v hv).1
  have hy := (stable s hw d v hv).2.1
  change panel A q v i j ∈ Y
  fin_cases i <;> fin_cases j
  · exact Y.smul_mem _ hv
  · exact Y.smul_mem _ hx
  · exact Y.smul_mem _ hy
  · exact Y.smul_mem _ hx
  · exact Y.add_mem (stable s hw d _ hx).1 (Y.smul_mem _ hv)
  · exact (stable s hw d _ hy).1
  · exact Y.smul_mem _ hy
  · exact (stable s hw d _ hy).1
  exact Y.add_mem (stable s hw d _ hy).2.1 (Y.smul_mem _ hv)

theorem panel_fixed {v : Primary G₀ Δ d} (hv : spatial G₀ Δ (-1) v.val = v.val)
    (q : ℝ) (i j : Fin 3) :
    spatial G₀ Δ (-1) (panel (angles s.geometry.conformal s.geometry.bounded d) q v i j).val =
      (panel (angles s.geometry.conformal s.geometry.bounded d) q v i j).val := by
  have hh : v.val ∈ parity Q Δ 1 := mem_parity.mpr (by rw [hv,one_smul])
  simpa only [one_smul] using mem_parity.mp (entries s _ (stable_parity s 1) hh q i j)

theorem panel_mono {v : Primary G₀ Δ d} (hv : v.val ∈ Visibility.monochrome Q Δ)
    (q : ℝ) (i j : Fin 3) :
    (panel (angles s.geometry.conformal s.geometry.bounded d) q v i j).val ∈
      Visibility.monochrome Q Δ :=
  entries s _ (fun _ hB _ hu => Visibility.spatial_mem s hB hu) hv q i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Color
end
