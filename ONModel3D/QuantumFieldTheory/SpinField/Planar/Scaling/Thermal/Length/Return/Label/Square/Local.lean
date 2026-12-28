module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Square.Mirror

/-! The transverse auxiliary site in the short two-mirror chain works
at every positive temperature in the free band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label

open NonGaussian NonGaussian.Bridge
open NonGaussian.Dipole.Label (Far)
open NonGaussian.NearLeg.Mirror (coordinate)
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Collision (State)

variable {ν : State} {r : ℕ} {x u v : Site}

private theorem turn (hν : Active ν) {p : Site} {h : ℕ} {i k : Fin 3} (hik : i ≠ k)
    (hp : 4*h ≤ (p i).natAbs) :
    fourPoint ν 0 0 p (Pi.single k (h:ℤ)) ≤
      4 * amplitude ν h * twoPoint ν (Pi.single k (h:ℤ)) := by
  obtain ⟨s,hs,hp'⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (4:ℤ)*h ≤ s * p i := by
    by_cases ht : 0 ≤ p i
    · exact ⟨1,.inl rfl, by omega⟩
    · exact ⟨-1,.inr rfl, by omega⟩
  let m : Site := Pi.single k (h:ℤ)
  let q : Site := Function.update m i (s * (2 * h))
  have hmi : m k = h := Pi.single_eq_same ..
  have hqk : q k = h := (Function.update_of_ne hik.symm _ _).trans hmi
  have hs' : s * q i = 2 * h := by
    rw [show q i = s * (2 * h) from Function.update_self ..]
    rcases hs with rfl | rfl <;> ring
  have hlength : (∑ j, (q j).natAbs) ≤ 3*h := by
    have hv (j : Fin 3) : (q j).natAbs =
        (if j = i then 2*h else 0) + (if j = k then h else 0) := by
      by_cases hj : j = i
      · subst j
        rcases hs with rfl | rfl <;> simp [q,hik] <;> omega
      · by_cases hj' : j = k
        · subst j
          simp [hqk,hik.symm]
        · simp [q,m,hj,hj']
    simp only [hv,Finset.sum_add_distrib]
    simp
    omega
  have h₁ := signed_mirror_bound hν (p := p) (q := q) (h := h) (r := 3*h) i hs
    (by omega) (by omega)
  have h₂ := mirror_bound hν (p := m) (q := q) (h := h) (r := h) k (by omega) (by omega)
  have hq : axial ν (3*h) ≤ twoPoint ν q := hν.magnetic_order.axis_le hlength
  have hle : twoPoint ν p ≤ twoPoint ν q := (hν.magnetic_order.le_axis_coord p i).trans
    ((hν.magnetic_order.antitone (by omega : 3*h ≤ (p i).natAbs)).trans hq)
  have he : twoPoint ν m = axial ν h := hν.axial_eq k h
  rw [← he] at h₂
  have hn := hν.amplitude_pos h
  have hm := hν.twoPoint_pos m
  apply le_of_mul_le_mul_right _ (hν.twoPoint_pos q)
  refine (origin_triangle hν p m q).trans ?_
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁' hm.le)
    (mul_le_mul h₂ hle (hν.twoPoint_nonneg p) (by positivity))).trans_eq ?_
  change _ = 4 * amplitude ν h * twoPoint ν m * twoPoint ν q
  ring

theorem transverse_bound (hν : Active ν) {h : ℕ}
    (hu : ∃ i, 4*h ≤ (u i).natAbs) (hv : ∃ j, 4*h ≤ (v j).natAbs) :
    fourPoint ν 0 0 u v ≤ 4 * amplitude ν h * (twoPoint ν u + twoPoint ν v) := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  obtain ⟨k,hik,hjk⟩ := (show ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
  let m : Site := Pi.single k (h:ℤ)
  apply le_of_mul_le_mul_right _ (hν.twoPoint_pos m)
  refine (origin_triangle hν u v m).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right (turn hν hik hi) (hν.twoPoint_nonneg v))
    (mul_le_mul_of_nonneg_right (turn hν hjk hj) (hν.twoPoint_nonneg u))).trans_eq ?_
  unfold m
  ring

theorem local_pair (hν : Active ν) (hu : Far r u x) (hv : Far r v x) :
    fourPoint ν x x u v ≤ 4 * amplitude ν (r/4) * (twoPoint ν (u-x) + twoPoint ν (v-x)) := by
  rw [center hν]
  exact transverse_bound hν
    ((coordinate hu).imp fun _ hh => (Nat.mul_div_le r 4).trans hh)
    ((coordinate hv).imp fun _ hh => (Nat.mul_div_le r 4).trans hh)

theorem local_upper (hν : Active ν) (hu : Far r u x) (hv : Far r v x) :
    fourPoint ν x x u v ≤ 8 * amplitude ν (r/4) * axial ν r := by
  refine (local_pair hν hu hv).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (magnetic hν hu) (magnetic hν hv))
    (mul_nonneg (by norm_num) (hν.amplitude_pos _).le)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label
