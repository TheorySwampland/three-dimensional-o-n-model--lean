module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Sweep.Bill
import UniqueCFT.Entropy.Pulse.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two halves are related by a single reflection preserving
the source state. Sum the geometric schedules on both halves. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Sweep

open Real Set Metric
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {Z : VonNeumannAlgebra H}
    {W B : Set ℂ} {C ε T : ℝ}
local notation "𝓜" => planeNet G.net

theorem half (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (v : Vacuum x)
    (h : Window G W Z ε) (hb : Range B) (hu : Pivot.Uniform x 𝓜 C) (hC : 0 ≤ C) :
    chargeAt x (𝓜 (region W B 2)) (𝓜 (region W B 0)) Z ≤
      ENNReal.ofReal ((10^20 * log (exp 1/ε))*C) := by
  let n := Pivot.count (ε/2)
  let R (s : ℝ) := 𝓜 (region W B s)
  let P (j : ℕ) := R (Pivot.position 2 j)
  have hm : Antitone R := fun _ _ hh => m.planar.isotone (anti W B hh)
  have hn : Pivot.position 2 n ∈ Ioc 0 (ε/100) := ⟨(height n).1,small h.size.1⟩
  have hp : Monotone P := monotone_nat_of_le_succ fun j =>
    hm (by rw [Pivot.position_succ]; linarith only [(height j).1])
  have hf (s : ℝ) : Apart (R s) Z :=
    h.far.mono (m.planar.isotone (region_sub _ _ _)) le_rfl
  refine (chargeAt_subadditive v.unit (hf 0)
    (hm (show Pivot.position 2 0 ≤ 2 by linarith only [(height 0).2]))
    (hm (height 0).1.le)).trans ?_
  refine (add_le_add (first m hr v h hb hu)
    ((chargeAt_subadditive v.unit (hf 0) (hp (Nat.zero_le n)) (hm hn.1.le)).trans
      (add_le_add ((Tip.partition (n := n) (Y := Z) (P := P) v
        (hf (Pivot.position 2 n)) (fun _ _ => hp (Nat.le_succ _))).trans (Finset.sum_le_sum fun j _ =>
          middle m hr v h hb hu j)) (last m hr v h hb hu hn)))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) hC,
    ← ENNReal.ofReal_add hC (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold n
  linarith only [mul_le_mul_of_nonneg_right (count_le h.size) hC]

theorem bound (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (hg : Disk.Great G ξ)
    (v : Vacuum (ξ T)) (h : Window G W Z ε)
    (hu : Pivot.Uniform (ξ T) 𝓜 C) (hC : 0 ≤ C) :
    chargeAt (ξ T) (𝓜 ((bottom ∩ W) ∩ roof)) (𝓜 (roof ∩ W)) Z ≤
      ENNReal.ofReal ((10^25 * log (exp 1/ε))*C) := by
  have h₁ := half m hr v h (B := innerDisk) (.inl rfl) hu hC
  have h₂ := half m hr v h (B := univ) (.inr rfl) hu hC
  rw [starts] at h₁
  rw [finishes] at h₂
  obtain ⟨u,hx,he⟩ := exchange hg
  have hn : 0 ∉ roof := by simp [roof_iff]
  have hh : J '' (roof ∩ W) = roof ∩ W := by
    rw [J_image]
    ext z
    exact and_congr (J_roof z) (h.invariant z)
  have h₃ : chargeAt (ξ T) (𝓜 (region W innerDisk 0)) (𝓜 (roof ∩ W)) Z ≤
      ENNReal.ofReal ((10^20 * log (exp 1/ε))*C) := by
    rw [← chargeAt_fixed u v.unit (hx T),he _ (region_open (.inl rfl) h.opened 0)
      (fun h => hn h.1.1),he _ (roof_open.inter h.opened) (fun h => hn h.1),
      h.fixed u he,halfway h.invariant,hh]
    exact h₂
  have hi := anti W innerDisk (show (0:ℝ) ≤ 2 by norm_num)
  rw [starts] at hi
  refine (chargeAt_subadditive v.unit h.far (m.planar.isotone hi)
    (m.planar.isotone (region_sub _ _ _))).trans ((add_le_add h₁ h₃).trans ?_)
  have hl : 0 ≤ log (exp 1/ε) := log_nonneg ((le_div_iff₀ h.size.1).mpr
    (by linarith only [h.size.2,Real.add_one_le_exp 1]))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_nonneg hl hC]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Sweep
end
