module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The actual scalar primitive has a third-order price in the
terminal coordinates. At those same walls its normalized gradient
cancels the normalized divergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter Real Set Stress.Fixed Peak Peak.Curvature Peak.Wall
open Stress.Fixed.Construction.Mesh
open Equator.Quiet.Profile (Primitive)
open WallFilter (grad grad_smul)
open scoped Topology

variable {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F O : Set Z} {m : Z → ℝ}
    {b : ℝ → ℝ} {t₀ c B r : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : Grid.Law} {V : ℕ → Fin 3 → Observable} {A : ℕ → Observable}

def stepReading (E : Correction Y F O m b t₀) (z : ℕ → Sample) (A : ℕ → Observable)
    (i : ℕ) : Observable := (Sample.size E (z i))⁻¹ • A i

def defect (E : Correction Y F O m b t₀) (z : ℕ → Sample)
    (V : ℕ → Fin 3 → Observable) (A : ℕ → Observable) (j : Fin 3) : ℕ → Observable :=
  stepReading E z (fun i => V i j + (1 / 3 : ℝ) • grad (exp (z i).j) (A i) j)

theorem defect_eq (j : Fin 3) (i : ℕ) :
    defect E z V A j i = stepReading E z (fun n => V n j) i +
      (1 / 3 : ℝ) • grad (exp (z i).j) (stepReading E z A i) j := by
  rw [defect, stepReading, stepReading, stepReading, grad_smul, Pi.smul_apply, smul_add,
    smul_comm (Sample.size E (z i))⁻¹ (1 / 3 : ℝ)]

variable (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hc : 0 < c)
    (hp : ∀ᶠ i in atTop, Primitive ν (V i) (exp (z i).j) (atStep E (z i)) c B
      (z i).ν (Sample.size E (z i)) (A i))
include hz ht hv hc hp

theorem primitive_price (hB : 0 < B) {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) :
    PowerPrice u (fun i => terminal (z i).j) (stepReading E z A) 3 := by
  refine ⟨2 * B, by positivity, fun r hr => ?_⟩
  filter_upwards [hp.filter_mono hu, (wallRatio_mem hz ht hc hr).filter_mono hu,
    (wallRatio_allowance hz ht hv hB hr).filter_mono hu] with i hi hm ha
  have hw := hi.reading _ hm
  have hq := hi.price _ hm
  rw [wallRatio_scale] at hw hq
  have hs := (hz i).size_pos
  have hl := hw.mono (half_le_self (mul_nonneg hr.le (Nat.cast_nonneg _)))
  have hx := hl.smul (Sample.size E (z i))⁻¹
  refine ⟨hx.bounded, hx.support, ?_⟩
  rw [stepReading, prediction_smul, abs_of_pos (inv_pos.mpr hs)]
  refine (mul_le_mul_of_nonneg_left hq (inv_pos.mpr hs).le).trans ?_
  dsimp only at ha
  simpa only [← mul_assoc, mul_comm (Sample.size E (z i))⁻¹ B,
    mul_assoc B _ (Sample.size E (z i)), inv_mul_cancel₀ hs.ne', mul_one] using ha

theorem defect_price (j : Fin 3) (hr : 0 < r) :
    Tendsto (fun i => prediction (defect E z V A j i) (initial r (z i).j)) atTop (𝓝 0) := by
  have hh := (primitive_error hz ht hv hc).const_mul B
  rw [mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => prediction_nonneg ..) ?_ hh
  filter_upwards [hp, wallRatio_mem hz ht hc hr] with i hi hm
  have hq := hi.component j hm
  rw [wallRatio_scale] at hq
  have hs := (hz i).size_pos
  rw [defect, stepReading, prediction_smul, abs_of_pos (inv_pos.mpr hs), initial]
  exact (mul_le_mul_of_nonneg_left hq (inv_pos.mpr hs).le).trans_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end
