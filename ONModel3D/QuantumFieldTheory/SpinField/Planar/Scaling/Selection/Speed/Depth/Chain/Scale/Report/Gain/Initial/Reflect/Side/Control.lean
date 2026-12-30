module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Pair.Triple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Stable.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Single-site and selection estimates at a common enlarged wall on either side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Reference Carrier
open NonGaussian Stress.Fixed Critical
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (cellValue)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)

local notation "Ω" => SpinConfiguration 2
local notation "moveBox" => StatisticalMechanics.move

variable (A : Type) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

/-- Uniform bounds for single faults and for many separated faults,
before specifying the pair of laws or the particular test. -/
structure Control (ν : ProbabilityMeasure Ω) (c C : ℝ) (r₀ : ℕ) (d : ℝ) : Prop where
  single : ∀ {m ℓ t : ℕ} {P : Sensor A 0 ℓ} {p q Q : Letters A} {κ δ θ : ℝ} {T : Word A m → ℝ},
    Reported ν Q P κ δ → r₀ ≤ ℓ → Rare Q p q T θ d → 2*(m+1) ≤ t →
    (m:ℝ)+1 ≤ d^c*t → ∀ z : Site, Charged P z t (d^(1/6:ℝ))
      (failure p q T θ (Real.sqrt d) ∘ Reference.shift z)
  physical : ∀ {ℓ m n R t K : ℕ} {p q Q : Letters A} {P : Sensor A 0 ℓ} {κ δ θ s : ℝ}
    {T : Word A m → ℝ}, Reported ν Q P κ δ → r₀ ≤ ℓ → Rare Q p q T θ d → n+m ≤ R →
    ((box n).card:ℝ) ≤ C*d^(-(1/10:ℝ)) → 2*(m+1) ≤ t → (m:ℝ)+1 ≤ d^c*t → 8*(t:ℝ) < s →
    chance Q (box R) (crowd p q T θ (Real.sqrt d) n K s) ≤ d^((K:ℝ)/20)
  stationary : ∀ {m n R t K : ℕ} {p q Q : Letters A} {θ s J : ℝ} {T : Word A m → ℝ},
    Separated Q d c J → (K:ℝ)+1 ≤ J → Rare Q p q T θ d → n+m ≤ R →
    ((box n).card:ℝ) ≤ C*d^(-(1/10:ℝ)) → 2*(m+1) ≤ t → (m:ℝ)+1 ≤ d^c*t → 8*(t:ℝ) < s →
    chance Q (box R) (crowd p q T θ (Real.sqrt d) n K s) ≤ d^((K:ℝ)/20)

private theorem radius {m r ℓ t : ℕ} {d c : ℝ} (hr : r ≤ ℓ) (ht : 2*(m+1) ≤ t)
    (he : (m:ℝ)+1 ≤ d^c*t) :
    r ≤ Tree.combine m ℓ ∧ 2*Tree.combine m ℓ ≤ width ℓ*t ∧
    (Tree.combine m ℓ:ℝ)/(width ℓ*t:ℕ) ≤ d^c := by
  have h₁ := Lift.combine_le ℓ (Nat.lt_succ_self m)
  refine ⟨hr.trans (Nat.le_add_left _ _),?_,?_⟩
  · refine (Nat.mul_le_mul_left 2 h₁).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ ht
  have ht₀ : 0 < width ℓ*t := Nat.mul_pos (width_pos _) (by omega)
  rw [div_le_iff₀ (Nat.cast_pos.mpr ht₀)]
  refine (Nat.cast_le.mpr h₁).trans ?_
  push_cast
  rw [mul_left_comm (d^c)]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

theorem control {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ r₀ : ℕ, ∃ ε > (0:ℝ), ∀ r ≥ r₀, ∀ d : ℝ, 0 < d → d ≤ ε → Control A ν c C r d := by
  obtain ⟨r₁,_,ε,hε,h₁⟩ := failure_charged (A := A) hν hc
  obtain ⟨r₂,_,δ,hδ,h₂⟩ := crowded (A := A) (D := C) hν hc
  obtain ⟨γ,hγ,hγ',h₃⟩ := stationary_crowded C
  refine ⟨max r₁ r₂,min ε (min δ γ),by positivity,?_⟩
  intro r hr d hd hd'
  obtain ⟨hdε,hall⟩ := le_min_iff.mp hd'
  obtain ⟨hdδ,hdγ⟩ := le_min_iff.mp hall
  constructor
  · intro m ℓ t P p q Q κ α θ T hp hℓ hq ht he
    obtain ⟨ha,hb,hc⟩ := radius (((le_max_left _ _).trans hr).trans hℓ) ht he
    exact h₁ hd hdε hp hq ha hb hc
  · intro ℓ m n R t K p q Q P κ α θ s T hp hℓ hq hn hv ht he hs
    obtain ⟨ha,hb,hc⟩ := radius (((le_max_right _ _).trans hr).trans hℓ) ht he
    refine h₂ hd hdδ hp hq hn hv ha hb hc ?_
    rw [Nat.cast_mul,mul_left_comm]
    exact mul_lt_mul_of_pos_left hs (Nat.cast_pos.mpr (width_pos _))
  · intro m n R t K p q Q θ s J T hp hK hq hn hv ht he hs
    obtain ⟨ha,hb,hc⟩ := h₃ hd hdγ hK
    have hd₁ := hdγ.trans (hγ'.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    exact (hp.crowd_bound hq hn (by omega : m ≤ t) he
      (by linarith only [hs,Nat.cast_nonneg (α := ℝ) t]) (Real.rpow_nonneg hd.le _)
      (Real.rpow_le_one hd.le hd₁ (by norm_num)) ha hb).trans (hc _ (Nat.cast_nonneg _) hv)

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
