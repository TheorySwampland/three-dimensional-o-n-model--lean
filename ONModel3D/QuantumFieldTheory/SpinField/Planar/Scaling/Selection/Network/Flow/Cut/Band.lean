module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Frequency
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Gap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! An empty interval above the reference band gives strict room for approximating its modes by magnetic words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Critical
open Equator.Rigid (normalizedKernel)
open Eliminate (low)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Eigen UnitRadius)
open Stress.Multiple.Expansion (modes orthogonal_decay)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {Δ B : ℝ} (s : Spectrum Q Δ)
    {P : Type*} {u : P → space Q Δ} {S : P → Prop} {q p d : ℝ}
local notation "K" => normalizedKernel Q
local notation "G" => magneticExtension K

include s

theorem removal_of_band (hB : 1 < B) (hp : 0 ≤ p)
    (he : low Q Δ p = low Q Δ d) (hq : (B⁻¹)^p < q)
    (ha : ∀ a ∈ Set.Icc 0 d, ∀ x : space Q Δ, Eigen G Δ a x →
      x ∈ closure (u '' {z | S z})) : Removal (radial K Δ B) u q S := by
  have hc := s.system.geometry.conformal
  have hb := s.system.geometry.bounded
  have ht : UnitRadius B⁻¹ := ⟨inv_pos.mpr (one_pos.trans hB),inv_le_one_of_one_le₀ hB.le⟩
  let _ := s.system.finite d
  let m := modes hc hb (s.system.finite d)
  refine removal_of_diagonal m.basis (w := fun i => (B⁻¹)^(m.degree i))
    (fun i => m.law i _ ht) ?_ (Real.rpow_nonneg ht.1.le _) hq
    (fun i => ha _ (m.range i) _ (m.law i))
  intro x hx
  have hx' : x ∈ (low Q Δ p)ᗮ := by rw [he]; exact hx
  exact orthogonal_decay hc hb hp ht hx'

theorem high (hB : 1 < B) (hd : 0 ≤ d) (hu : DenseRange u) :
    Removal (radial K Δ B) u ((B⁻¹)^d) (fun _ => True) := by
  have h := zero_lt_one.trans hB
  refine removal_of_band s (d := d+1) hB (by positivity : 0 ≤ d+1) rfl
    (Real.rpow_lt_rpow_of_exponent_gt (inv_pos.mpr h) (inv_lt_one_of_one_lt₀ hB)
      (lt_add_one _)) ?_
  intro _ _ x _
  change x ∈ closure (u '' Set.univ)
  rw [Set.image_univ]
  exact hu x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
