module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Journal.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Journal.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Short
import Mathlib.Tactic.Ring

/-! The rounded polygon and its disk have a square-root discrepancy
on the original translated bands. The arm law is used at relative
lengths at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse
open Probe.Straight

variable {S : Finset Sweep.Site → ℝ} {M q t L A δ C v : ℝ} {n k : ℕ}

theorem journal (hs : StripEntropy S M) (hu : Edge.Upper S) (hl : Edge.Short S)
    (ha : ∀ k : ℕ, ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, ∀ u ∈ Ioc (0:ℝ) 1,
      (∫ s in Potential.band k, arm S u (t+s)) ≤ A * u ^ (-1/4:ℝ)) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      IntegrableOn (fun s => J S n (t+s)) (Potential.band k) ∧
      (∫ s in Potential.band k, |J S n (t+s)|) ≤ C * √(turn n) := by
  intro k
  obtain ⟨A,hA,ha'⟩ := ha k
  obtain ⟨B,b,hB,hb⟩ := hl k
  obtain ⟨D,d,hD,hd⟩ := hu k
  have hA' := zero_le_one.trans hA
  refine ⟨(B*A + D) * ((2*π)^(1/4:ℝ) * √2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 10,eventually_ge_atTop b,eventually_ge_atTop d]
    with n hn hn₁ hn₂ t
  let L := -log (1-turn n)
  obtain ⟨hL,hs',hh⟩ := journal_length hn
  have hL' : L ≤ 1 := hs'.trans hh
  obtain ⟨U,_,hU,h₁,h₂⟩ := hb n hn₁ L hL hL'
  obtain ⟨V,hm,hV,h₃,h₄,h₅⟩ := hd n hn₂
  have ha'' : Leakage.ArmBound S k (t-L) L A 0 := by
    intro z _ u hu'
    rw [add_zero]
    exact ha' _ u hu'
  obtain ⟨hi,hi'⟩ := h₂ (t-L) A 0 hA le_rfl ha''
  obtain ⟨hj,hj'⟩ := Edge.translate hm hV h₃ h₄ hL (t-L)
  obtain ⟨hg,hg'⟩ := journal_path hs (by omega : 2 ≤ n) hL rfl hU hV h₁ h₅ hi hj
  rw [sub_add_cancel] at hg hg'
  refine ⟨hg,hg'.trans ((add_le_add hi' hj').trans ?_)⟩
  rw [add_zero]
  have hx : L ≤ L ^ (3/4 : ℝ) := by
    simpa using rpow_le_rpow_of_exponent_ge hL hL' (by norm_num : (3/4:ℝ) ≤ 1)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx
    (show 0 ≤ D*(n:ℝ)^(1/4:ℝ) by positivity))).trans ?_
  exact (le_of_eq (by ring : B * (A * (n:ℝ)^(1/4:ℝ)) * L^(3/4:ℝ) +
    D * (n:ℝ)^(1/4:ℝ) * L^(3/4:ℝ) =
    (B*A + D) * ((n:ℝ)^(1/4:ℝ) * L^(3/4:ℝ)))).trans
      ((mul_le_mul_of_nonneg_left (journal_price hn hL hs') (by positivity)).trans_eq
        (mul_assoc ..).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
