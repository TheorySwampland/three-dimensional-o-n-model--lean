module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Lower.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Lower.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Retain

/-! The two conclusions of `twoleg/jump.md` (6) in finite volume.
The same estimate covers a free graph and one with exterior vertices
identified before starting the field path. The initial radii can be
nonconstant and all constants are independent of the temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge Arrival

namespace Lower

variable {I : Type} [Fintype I] [DecidableEq I] {q r : Option I → ℝ} {β f h : ℝ}
    {s t B N : ℕ} {z : Site} {D : Finset Site}

theorem bounds (π : ↥(box N) → I) (S : Finset I) (hh : 0 ≤ h)
    (hβ : β ∈ Set.Ioc 0 betaChi) (hB : 6 ≤ B)
    (hc : 54 * slidingConstant * expense ≤ B) (hs : B ≤ s)
    (ht : 1 ≤ t) (hts : t ≤ s) (hd : (t:ℝ)^3 ≤ D.card)
    (hx : ∀ i ∈ D, ‖i‖ + (↑(s/B : ℕ) : ℝ) ≤ 3*(s:ℝ))
    (hq : 0 ≤ q) (hb : 0 < q none) (hr : 0 ≤ r) (hR : r ≤ q) (he : r none = q none)
    (hf : 0 ≤ f) (hf' : f ≤ level β s * Real.sqrt (q none))
    (hclear : Linear.Clear ((q ∘ some) ∘ π) z (4*s)) :
    let G := Ring.identify (freeGraph hβ.1.le (box N)) π
    let P := π ∘ place N z
    (∀ i ∈ box (3*s), response (ghost G S hh) q (some (P i)) none ≤ f) →
      Loss.damage (ghost G S hh) q (box (3*s)) (some ∘ P) r ≤
        cutoff (portion B) β s t * ((box (3*s)).card:ℝ)^2 →
      Loss.damage G (q ∘ some) D P (r ∘ some) / (D.card:ℝ)^2 ≤ 2 * level β s ^ 2 ∧
      2 * ((bad G (r ∘ some) P D s (portion B * X β s)).card:ℝ) * (s:ℝ)^2 ≤
        D.card * (t:ℝ)^2 := by
  intro G P hcap hdmg
  have h₀ : 0 < (D.card:ℝ) := (pow_pos (Nat.cast_pos.mpr ht) 3).trans_le hd
  have h₁ : f^2 / q none ≤ level β s ^ 2 := by
    rw [div_le_iff₀ hb]
    exact (pow_le_pow_left₀ hf hf' 2).trans_eq (by rw [mul_pow,Real.sq_sqrt hb.le])
  have hD : D ⊆ box (3*s) := by
    intro i hi
    rw [mem_box_norm]
    push_cast
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hx i hi)
  have hp := portion_pos (show 1 ≤ B by omega)
  have hs' : 1 ≤ s := by omega
  refine ⟨?_,for_count hp hβ hs' hts hd
    ((lattice π S hh hβ hB hc hs hx hq hb hr hR he hf hf' hclear hcap).trans hdmg)⟩
  refine (Loss.physical_remove G S hh (box (3*s)) P hq hb hr hR he hD h₀
    (fun i hi => hcap i (hD hi)) (hdmg.trans (for_square hp hs' hd β))).trans ?_
  linarith only [h₁]

end Lower
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
