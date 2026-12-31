module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform bounds for a homogeneous source at arbitrary amplitude.
The input layer order and the output test moment depend only on the
requested orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power

open Finset Reference NonGaussian MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Cost normAt_lift)
open Chain.Scale.Report.Gain.Carrier.Balance (table_integral)
open Chain.Scale.Report.Gain.Carrier.Spin (mean_moment)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean_decays)
open Actual.Update.Ring (input Step Physical)
open Actual.Update.Dual (Priced reading reading_one)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s k : ℕ} {z : Letters A} {ν : ProbabilityMeasure Ω} {η δ : ℝ}

theorem average_priced (hz : ∀ S x, 0 < entries z S x) (s : ℕ) (hk : 0 < k) :
    Priced z k 0 1 (average hz s) := by
  intro n hn f
  rw [average_apply,table_integral,pow_zero,mul_one,one_mul,← normAt_lift z k hn f]
  exact mean_moment _ hk

def output (d k : ℕ) := max (input d k) (input (d+1) k)
def demand (d K k : ℕ) := max (input d K) (output d k)

theorem result (h : Physical ν η) (m d K k a : ℕ) (hd : 0 < d) (hK : 0 < K)
    (hk : 0 < k) (hδ : 0 < δ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {L : Channel (width m) A} (hc : Meet.Mixing.Interior L)
      (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
      {s : ℕ} {v : Pair A s} {D : ℝ},
      Step ν hc q z η → 0 < D → Bound q z (demand d K k) k a δ D v →
      Bound z q K (output d k) (a+3*(d+1)) c (C*D^(d+1)) (update hc hq hz s d v) := by
  obtain ⟨c,hc₀,C,hC,ht⟩ := Field.result h m d K hK hδ zero_lt_one
  obtain ⟨_,_,P,hP,_,hp⟩ := Dual.result h m d k a hk hδ zero_lt_one
  obtain ⟨_,_,Q,hQ,_,hr⟩ := Dual.result h m (d+1) k 0 hk hδ zero_lt_one
  refine ⟨c,hc₀,C+C+(P+Q),by positivity,?_⟩
  intro A _ _ _ _ q z L hc hq hz s v D hs hD hv
  let u := D⁻¹ • v
  have hu : Bound q z (demand d K k) k a δ 1 u := by
    simpa only [abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne'] using hv.scale D⁻¹
  have h₀ := ht hc hq hz hs (hu.field.mono (le_max_left _ _) le_rfl le_rfl)
  have h₁ : Cost q (input d k) (a+3*d) (1*P) (reading hc hq d u.1 u.2) := by
    refine ⟨?_,(hp hc hq hz hs (hu.field.mono
      ((le_max_left _ _).trans (le_max_right _ _)) le_rfl le_rfl) (Dual.priced hu.row) zero_le_one).1⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    exact reading_one
  have h₂ : Cost q (input (d+1) k) (0+3*(d+1)) (1*Q)
      (reading hc hq (d+1) u.1 (average hz s)) :=
    ⟨reading_one,(hr hc hq hz hs (hu.field.mono
      ((le_max_right _ _).trans (le_max_right _ _)) le_rfl le_rfl)
      (average_priced hz s hk) zero_le_one).1⟩
  have h₃ : Bound z q K (output d k) (a+3*(d+1)) c (C+C+(P+Q)) (update hc hq hz s d u) := by
    have h₄ := (h₁.mono (by positivity) (le_max_left _ (input (d+1) k))
      (by omega : a+3*d ≤ a+3*(d+1)) (one_mul P).le).add
        (h₂.mono (by positivity) (le_max_right _ _) (by omega) (one_mul Q).le)
    exact ⟨(zeroMean_decays hK h₀).mono le_rfl le_rfl (le_add_of_nonneg_right (by positivity)),
      h₄.mono (by positivity) le_rfl le_rfl (le_add_of_nonneg_left (by positivity))⟩
  have he : v = D • u := (smul_inv_smul₀ hD.ne' v).symm
  rw [he,update_scale]
  simpa only [abs_of_pos (pow_pos hD (d+1)),mul_comm (D^(d+1))] using h₃.scale (D^(d+1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power
end
