module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Prepared
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Absorb the remaining profile-length power on any fixed
positive curvature band. -/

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

open Raw.Radial (budget total)
open Raw.Radial.Data (rate)

def constant (H C K : ℝ) :=
  K * (C*(H^2)^C) * (exp 1+1) * ((10^22:ℝ)^(1/8:ℝ)) * H *
    (10^20)^3 * budget (H^2) C

theorem constant_pos {H : ℝ} (hH : 1 ≤ H) (hc : 1 ≤ C) (hk : 1 ≤ K) :
    0 < constant H C K := by
  have ha := zero_lt_one.trans_le hH
  have hb := zero_lt_one.trans_le hc
  have hd := zero_lt_one.trans_le hk
  have he := Radial.budget_pos (H^2) C
  unfold constant
  positivity

theorem span_bound {H σ : ℝ} (hH : 1 ≤ H) (hσ : σ ∈ Icc H⁻¹ H) :
    Profile.span σ ≤ H^2 ∧ (Source.Gate.width σ)⁻¹ ≤ H := by
  let P : Tile := ⟨0,σ,0,1,0,1,1,1⟩
  have hh : P.Band H := ⟨hH,⟨le_rfl,zero_le_one⟩,hσ,
    by change ‖(0:Point 2)‖ ≤ H; rw [norm_zero]; exact zero_le_one.trans hH⟩
  exact ⟨hh.span_le,hh.width_inv⟩

theorem constant_bound {H σ : ℝ} (hH : 1 ≤ H) (hσ : σ ∈ Icc H⁻¹ H)
    (hc : 1 ≤ C) (hk : 1 ≤ K) (a : ℝ) :
    rate σ C K a ≤ constant H C K * a^2 := by
  obtain ⟨hl,hw⟩ := span_bound hH hσ
  have ht := zero_lt_one.trans_le hH
  have hs := (inv_pos.mpr ht).trans_le hσ.1
  have hv := width_pos hs
  have hh := one_pos.trans_le (Profile.span_one hs)
  have hp := zero_lt_one.trans_le hc
  have hK := zero_lt_one.trans_le hk
  have hb : budget (Profile.span σ) C ≤ budget (H^2) C := by
    unfold budget
    gcongr
  have he := Radial.budget_pos (Profile.span σ) C
  have hf := Radial.budget_pos (H^2) C
  unfold Radial.Data.rate Radial.total
  refine le_trans (b := K*a^2*(C*(H^2)^C)*(exp 1+1)*((10^22:ℝ)^(1/8:ℝ))*H*
    (10^20)^3*budget (H^2) C) ?_ ?_
  · gcongr
  unfold constant
  exact le_of_eq (by ring)

theorem compact_curves {H σ : ℝ} (hH : 1 ≤ H) (hσ : σ ∈ Icc H⁻¹ H)
    (hn : log H ≤ n) : σ ∈ Icc (exp (-n)) (exp n) := by
  have hh := (log_le_iff_le_exp (zero_lt_one.trans_le hH)).mp hn
  rw [exp_neg]
  exact ⟨((inv_le_inv₀ (exp_pos n) (zero_lt_one.trans_le hH)).mpr hh).trans hσ.1,
    hσ.2.trans hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
