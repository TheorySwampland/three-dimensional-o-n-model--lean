module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Axial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A relay at a given radius only demands the hit with radius eleven
times larger. Iterating over four dyadic steps recovers the entire
second-harmonic ratio on a single free graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture

open Filter
open scoped Topology InnerProductSpace

open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Length
open NonGaussian.Qualification (amplitude)

variable {β D K A η C c : ℝ} {i j N : ℕ} {z : Site} {e : Site × Site}

def leg (β : ℝ) (i : ℕ) := amplitude (XY.freeState β) (2^i)

theorem leg_pos (hb : 0 < β) (i : ℕ) : 0 < leg β i := Ratio.amplitude_pos hb _

theorem leg_eq (hb : 0 < β) (i : ℕ) : leg β i = relative β i * g β i := by
  rw [relative, g, div_mul_cancel₀ _ (free_axial_pos hb _).ne']
  rfl

theorem wider (hb : 0 ≤ β) {s t : ℕ} (hst : s ≤ t) :
    hit hb N s z e ≤ hit hb N t z e := by
  classical
  by_cases h : e.1 ∈ box N ∧ e.2 ∈ box N
  · let a : ↥(box N) := ⟨e.1, h.1⟩
    let b : ↥(box N) := ⟨e.2, h.2⟩
    rw [← Prod.eta e, ← show (a.val,b.val) = (e.1,e.2) by rfl, Arrival.hit_eq, Arrival.hit_eq]
    exact ENNReal.toReal_mono (Arrival.visit_finite _ zero_le_one)
      (Arrival.visit_mono _ (fun _ hx => Critical.Cut.box_subset hst hx))
  simp only [hit, dite_eq_right h, le_refl]

theorem lifted {x y v u q d t : ℝ}
    (hu : 0 < u) (ht : 0 < t) (hK : 0 ≤ K)
    (hx : 0 ≤ y) (hr : x^2 * u ≤ K * y * q)
    (hs : q * t ≤ K * v^2 * d) :
    (x * (t*u))^2 ≤ K^2 * (y * (t*u)) * (v * (d*v)) := by
  have ht' := mul_le_mul_of_nonneg_right hr (mul_nonneg ht.le (mul_nonneg ht.le hu.le))
  calc
    _ = x^2 * u * (t * (t * u)) := by ring
    _ ≤ K * y * q * (t * (t * u)) := ht'
    _ = K * y * (t * u) * (q * t) := by ring
    _ ≤ K * y * (t * u) * (K * v^2 * d) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem absorb {x y u v w : ℝ} (hy : 0 ≤ y) (hA : 0 ≤ A) (hv : 0 ≤ v)
    (hC : 0 ≤ C) (h : (x*u)^2 ≤ K^2 * (y*u) * v)
    (hp : u ≤ A*w) (hr : y*w ≤ C*v) (hk : K^2 * A ≤ C) :
    x*u ≤ C*v := by
  apply le_of_sq_le_sq _ (mul_nonneg hC hv)
  apply h.trans
  calc
    _ ≤ K^2 * (y*(A*w)) * v := by gcongr
    _ = K^2 * A * (y*w) * v := by ring
    _ ≤ K^2 * A * (C*v) * v := by gcongr
    _ ≤ C * (C*v) * v := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture
end
