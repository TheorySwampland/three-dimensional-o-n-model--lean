module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Eigen

/-! Annihilation on individual eigenspaces passes to every band and,
by heating the finite cuts, to the entire magnetic Hilbert space. -/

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

include s in
theorem on_band (h : ∀ d ∈ Set.Icc (0:ℝ) p, ∀ u : E, Eigen K₁ Δ d u → ⟪x,u⟫ = 0)
    (hz : z ∈ Band K₁ Δ p) : ⟪x,z⟫ = 0 := by
  let b := modes s.geometry.conformal s.geometry.bounded (s.finite p)
  have he (i) : b.component x i = 0 := by
    have hh := h _ (b.range i) (b.basis i).val (b.law i)
    rw [Stress.Multiple.Expansion.Modes.component,real_inner_comm,hh,zero_smul]
  have hm := (b.residual x).1
  simp only [he,Finset.sum_const_zero,sub_zero] at hm
  exact ((Band K₁ Δ p).mem_orthogonal' _).mp hm _ hz

include s in
theorem exhaust (h : ∀ p : ℝ, ∀ u ∈ Band K₁ Δ p, ⟪x,u⟫ = 0) : x = 0 := by
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  have heat (t : ℝ) (ht : 0 < t) (hu : t < 1) (v : E) : ⟪x,flow K₁ Δ t v⟫ = 0 := by
    have he := (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) (tendsto_flow hc hb one_pos ht hu v)
    exact tendsto_nhds_unique he (tendsto_const_nhds.congr fun n =>
      (h _ _ (band_invariant hc hb ⟨ht,hu.le⟩ _ _ (cut_mem hc hb _ v))).symm)
  apply inner_lift_ext
  intro f
  have ht := ((S_deriv_one hc f).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio 1))
  have he := (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) ht
  rw [S_one] at he
  rw [inner_zero_left]
  refine tendsto_nhds_unique he (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with t hu
  have hm := heat t hu.1 hu.2 (Stress.Insertion.Radial.lift K₁ Δ f)
  rw [flow_lift hc hb ⟨hu.1,hu.2.le⟩] at hm
  exact hm.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Descendant
end
