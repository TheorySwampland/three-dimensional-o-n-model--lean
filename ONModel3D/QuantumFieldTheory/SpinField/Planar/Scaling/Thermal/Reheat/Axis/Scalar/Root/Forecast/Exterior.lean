module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith

/-! One exterior cutoff tends to infinity in physical units.
Every fixed exterior word is eventually supported by this record,
including words whose windows come close to the unit sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open Contact (innerRadius project ScalarTest)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Exterior)
open Planar.Recovery (location)
open Infrared.Moving (sample scaledMesh scaledUnit word)

def cutoff (a : ℕ → Spacing) (k : ℕ) := ⌈(k : ℝ) / (a k).val⌉₊

def record (a : ℕ → Spacing) := Infrared.Panel.outer (scaledMesh size ∘ a) (cutoff a)

variable {A : Block} {S : LatticeFamily}

theorem site_mem (a : ℕ → Spacing) (k : ℕ) (x : Site)
    (hu : ‖location (a k) x‖ ≤ k)
    (hl : 1 < radius (location (a k) x)) :
    x ∈ record a k := by
  have he : ‖location (a k) x‖ = (a k).val * ‖x‖ := norm_sample_site _ _
  refine Finset.mem_sdiff.mpr ⟨mem_box_norm.mpr ?_,fun hx => ?_⟩
  · refine le_trans ?_ (Nat.le_ceil ((k : ℝ) / (a k).val))
    rw [le_div_iff₀ (a k).property,mul_comm,← he]
    exact hu
  have hh := mem_box_norm.mp hx
  rw [Nat.cast_mul,Nat.cast_ofNat,Function.comp_apply,mesh] at hh
  have hp := mul_pos (by norm_num : (0:ℝ) < 32) (a k).property
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (inv_nonneg.mpr hp.le))
    (by norm_num : (0:ℝ) ≤ 16))
  have hr := Collision.Ring.radius_le_two_norm (location (a k) x)
  rw [Stress.Geometry.interaction_radius] at hr
  rw [he] at hr
  linarith only [hl,hr,mul_le_mul_of_nonneg_left hh' (a k).property.le,
    mul_inv_cancel₀ hp.ne']

theorem exterior_sites (a : ℕ → Spacing) (hA : Exterior A) :
    ∀ᶠ k in atTop, ∀ j x, location (a k) x ∈ tsupport ⇑(A.f j) → x ∈ record a k := by
  have hc : IsCompact (⋃ j, tsupport ⇑(A.f j)) := isCompact_iUnion hA.compact
  obtain ⟨M,hM⟩ := hc.isBounded.exists_norm_le
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop M] with k hk j x hx
  exact site_mem a k x ((hM _ (Set.mem_iUnion.mpr ⟨j,hx⟩)).trans hk) (hA.outer j _ hx)

theorem exterior (hS : IsRawField S) (a z : ℕ → Spacing) (hA : Exterior A) :
    ∀ᶠ k in atTop,
      DependsOn (sample hS (a k) (z k) (word A)) (record a k : Set Site) := by
  filter_upwards [exterior_sites a hA] with k hs
  intro σ τ heq
  apply congrArg (word A).rule
  refine funext fun (j : Fin A.n) => ?_
  simp only [smul_apply,smul_eq_mul]
  congr 1
  change (z k).val * S (a k) σ (componentTest (A.l j) (A.f j)) =
    (z k).val * S (a k) τ (componentTest (A.l j) (A.f j))
  apply ((lattice_scaled hS (fun _ => z k) (a k)).2 σ _).unique
  apply ((lattice_scaled hS (fun _ => z k) (a k)).2 τ _).congr_fun
  intro x
  by_cases hx : location (a k) x ∈ tsupport ⇑(A.f j)
  · rw [heq x (hs j x hx)]
  have hz : A.f j (location (a k) x) = 0 :=
    Function.notMem_support.mp fun h => hx (subset_tsupport _ h)
  have hz' : componentTest (N := 2) (A.l j) (A.f j) (location (a k) x) = 0 := by
    exact (componentTest_apply (N := 2) (A.l j) (A.f j) _).trans (by rw [hz,zero_smul])
  unfold location at hz'
  erw [hz']
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
end
