module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Annulus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Remove the moving outer annulus on compact curvature bands,
uniformly in the entire positive family of chord thresholds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (Window)
open Source.Gate (width width_pos scale)
open Final.Moment (Range MixedPrice MixedEstimate)
open scoped ContDiff Topology BoundedContinuousFunction

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {O : Set (FieldLaw 2)}
    {C K ε κ N ξ B : ℝ} {m : ℕ}

open Raw.Radial (Data)
open Peak (Sample)

variable {δ C₀ n : ℝ} {z : Sample}

theorem annulus (h : Prepared s 0) : Annulus s := by
  obtain ⟨δ,hδ,C₀,h₀,U,hu,hf,h⟩ := h
  refine ⟨δ,hδ,C₀,h₀,U,hu,hf,?_⟩
  intro r hr H hH η hη
  obtain ⟨C,hC,K,hK,ε,hε,h⟩ := h r hr
  have hc := constant_pos hH hC hK
  have he := Data.uniform (one_le_pow₀ hH (n := 2)) (div_pos hη hc)
  filter_upwards [he,eventually_ge_atTop 0] with n hn h₁
  obtain ⟨N,ξ,hξ,h⟩ := h (max n (log H))
  refine ⟨N,ξ,hξ,?_⟩
  intro z hz ho hd hx t ht σ hσ μ hμ M F w u
  obtain ⟨hm,h⟩ := h z hz ho hd hx
  have hσ' := compact_curves hH hσ ((le_max_right ..).trans hm)
  obtain ⟨hv,hw⟩ := h t ht σ hσ' μ hμ
  have hi := hn hv ((le_max_left ..).trans hm) h₁ (span_bound hH hσ).1 hC hK hε hw
  refine hi.trans ?_
  refine (mul_le_mul_of_nonneg_left (constant_bound hH hσ hC hK (s.size z))
    (div_pos hη hc).le).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
