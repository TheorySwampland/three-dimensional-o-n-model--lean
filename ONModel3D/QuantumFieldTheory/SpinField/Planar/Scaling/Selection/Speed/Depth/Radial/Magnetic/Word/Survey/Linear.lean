module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Lens

/-! The raw comparison requires a test of the whole ring record,
a marked ring and the original two signs. A common bound on the
normalized physical mark automatically pays the pair as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Recovery.Letter
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] {b : ℕ}
    (K : Channel b (A × Tag.Bits))
    (Y : Signal.Mark → ℕ × Finset Site) (w : List Signal.Mark)
    (i : Index w) (r : ℝ)

local notation "T" => panel K Y (fun c y => r * Tag.mark c y) w
local notation "V" => sites K Y w
local notation "B" => A × Tag.Bits

open Meet.Mixing (mean)
open Profile (test base)
open Profile.Panel (tested)
variable [MeasurableSpace A] {σ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : ℤ → Expansion σ (A × Tag.Bits) X) (s : σ) (n : ℤ) (p : Letters (A × Tag.Bits))
    (x : X) {k : ℕ} {C δ : ℝ}
local notation "G" => Profile.test U s n
local notation "P" => mean p V
local notation "Q" => base ∘ G

theorem raw (hq : (T).Positive Q) (hu : (T).Positive P) (hc : 1 ≤ C)
    (hb : ∀ i, |r| ≤ C * Real.sqrt (base (G (reference K Y (fun c y => r * Tag.mark c y) w i))))
    (he : 0 ≤ δ)
    (hj : tested U s n p x univ (joint K Y w) k ≤ δ)
    (hs : ∀ i, tested U s n p x univ
      (fun z : Output Y w B i × Bool => reported K Y w i z.1 z.2) k ≤ δ)
    (hp : ∀ i, tested U s n p x univ (compared K Y w i) k ≤ δ) :
    (((T).ordinary G P (Profile.test_graded U s n) hq hu).table x).Raw k (C^2) (2*δ) := by
  refine Panel.raw_of_tests U s n p x hq hu (Output Y w B)
    (fun i => lens K Y w i r) he hj ?_ ?_ (fun i _ => hs i) (fun i _ => hp i)
  · intro j _ b
    have h : 0 < base (G ((T).pair j)) := hq.pair j
    change |(base (G ((T).pair j)))⁻¹ * (r^2 * Tag.sign b)| ≤ C^2
    rw [abs_mul,abs_mul,Tag.abs_sign,mul_one,abs_of_pos (inv_pos.mpr h),
      inv_mul_le_iff₀ h,mul_comm _ (C^2),abs_pow]
    have hv : |r|^2 ≤ (C * Real.sqrt (base (G ((T).pair j))))^2 :=
      pow_le_pow_left₀ (abs_nonneg r) (hb j) 2
    rw [mul_pow,Real.sq_sqrt h.le] at hv
    exact hv
  intro j _ b
  have h : 0 < base (G ((T).pair j)) := hq.pair j
  change |(Real.sqrt (base (G ((T).pair j))))⁻¹ * (r * Tag.sign b)| ≤ C^2
  rw [abs_mul,abs_mul,Tag.abs_sign,mul_one,abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr h))]
  refine le_trans ?_ (le_self_pow₀ hc (by decide : (2:ℕ) ≠ 0))
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr h),mul_comm]
  exact hb j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
