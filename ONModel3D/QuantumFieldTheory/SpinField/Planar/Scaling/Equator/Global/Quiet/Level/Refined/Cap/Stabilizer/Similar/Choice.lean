module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Exception
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Chart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose a single symmetric annulus and its rescaled image, with exact cuts in both charts, strictly inside any prescribed exterior collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar

open Set Metric Filter
open Loop.Time
open Refined.Cell (Dilates InteriorExact ExteriorExact chartRadius envelope)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Swap (Narrow)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {c : ℂ} {R b i o u s s' α κ r₀ : ℝ}

local notation "P" => planeNet G.net
local notation "W" => placed (planeNet G.net) s
local notation "W'" => placed (planeNet G.net) s'

variable [TopologicalSpace.SeparableSpace H]

theorem choose (q : Lower.Source G τ V) (hd : Dilates G) (hs : 0 < s) (hs' : 0 < s')
    (ht : Target W κ c b) (ht' : Target W' κ 0 (α*b))
    (hα : 0 < α) (hu : 0 < u) (h₀ : r₀ ∈ Ioo (0:ℝ) 1) :
    ∃ i o δ δ', Narrow b i o ∧ Pair W κ c b δ i o ∧
      Pair W' κ 0 (α*b) δ' (α*i) (α*o) ∧
      α*o ≤ α*b+u/1024 ∧ α*o < α*b/r₀ ∧
      α*b-u/1024 ≤ α*i ∧ α*b*r₀ < α*i := by
  have hb := ht.positive
  have h : b < 2 := by linarith only [ht.room,dist_nonneg (x := c) (y := 0)]
  have h' : α*b < 2 := by simpa using ht'.room
  have he := (sparse q hd ht).union
    ((sparse q hd ht').preimage (mul_right_injective₀ hα.ne'))
  have hv : b < b/r₀ :=
    (lt_div_iff₀ h₀.1).mpr (mul_lt_of_lt_one_right hb h₀.2)
  have hl : b < min (1001/1000*b) (min (b+u/1024/α) (b/r₀)) :=
    lt_min (by linarith only [hb]) (lt_min (lt_add_of_pos_right _ (by positivity)) hv)
  obtain ⟨o,ho,h₁,h₂⟩ := (he.dense_compl ℝ).exists_between hl
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₂
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₃
  have hn := Swap.symmetric hb h ⟨h₁,h₂⟩
  have hn' := narrow hα h' hn
  have hh : Radius.Selected P 0 c (chartRadius κ) b (b^2/o) o :=
    by_contra fun h => ho (.inl ⟨⟨h₁,h₂⟩,h⟩)
  have hh' : Radius.Selected P 0 0 (chartRadius κ) (α*b) (α*(b^2/o)) (α*o) := by
    rw [show α*(b^2/o) = (α*b)^2/(α*o) by
      have hp := hn.outside
      field_simp]
    exact by_contra fun h => ho (.inr ⟨⟨hn'.upper,hn'.right⟩,h⟩)
  refine ⟨_,_,_,_,hn,hn.pair hs hd ht hh,hn'.pair hs' hd ht' hh',?_⟩
  have h₅ : α*o ≤ α*b+u/1024 := by
    have hp := (lt_div_iff₀' hα).mp (show o-b < u/1024/α by linarith only [h₃])
    linarith only [hp]
  have h₆ : o*r₀ < b := (lt_div_iff₀ h₀.1).mp h₄
  have h₇ : b-b^2/o ≤ o-b := by
    apply le_of_mul_le_mul_right _ hn.outside
    linarith only [hn.product,sq_nonneg (o-b)]
  refine ⟨h₅,(lt_div_iff₀ h₀.1).mpr (by rw [mul_assoc]; exact mul_lt_mul_of_pos_left h₆ hα),
    by linarith only [h₅,mul_le_mul_of_nonneg_left h₇ hα.le],?_⟩
  rw [mul_assoc]
  refine mul_lt_mul_of_pos_left ((lt_div_iff₀ hn.outside).mpr ?_) hα
  rw [sq,mul_assoc,mul_comm r₀ o]
  exact mul_lt_mul_of_pos_left h₆ hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar
end
