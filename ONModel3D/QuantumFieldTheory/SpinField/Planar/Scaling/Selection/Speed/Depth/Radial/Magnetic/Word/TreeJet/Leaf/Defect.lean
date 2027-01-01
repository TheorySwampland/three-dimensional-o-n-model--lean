module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Partial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cost of clipping a single record is measured with the full signed joint density. A later marginal test can therefore retain all coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

open Profile (Panel base)
variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Panel A) (g : T.Test → X → Direction) (x : X) (q : T.Test → ℝ)
    (hg : ∀ f, Arm.Graded (g f)) (hq : T.Positive (base ∘ g)) (hp : T.Positive q)
local notation "W" => T.ordinary g q hg hq hp
local notation "t₀" => Arm.Ordinary.table W x


variable {c B α : ℝ}

def defect (k : ℕ) (B : ℝ) := ((k:ℝ)+1)*(2*B)^2

def Directional (k : ℕ) (r C₀ δ c B : ℝ) (j : ℕ) : Prop :=
  ∀ i ∈ T.legs, ∑ o ∈ T.atoms, testNorm k r (g (T.joint o) x *
    (T.leg g o i x - clip k r C₀ δ (T.leg g o i x))) ≤ exp (-c*j)*defect k B

theorem weighted (o : T.Ω) (ho : o ∈ T.atoms) :
    C ((t₀).q o) * (t₀).density o = g (T.joint o) x := by
  have h : base (g (T.joint o)) ≠ 0 := (hq.joint o ho).ne'
  change C (base (g (T.joint o))) * Profile.unitSeries (g (T.joint o)) x = _
  rw [Profile.unitSeries,ite_eq_right h,← mul_assoc,← map_mul,mul_inv_cancel₀ h,map_one,one_mul]

theorem directional (k : ℕ) (C₀ : ℝ) (hc : 0 < c) (hB : 1 ≤ B)
    (ha : 0 < α) (hd : 0 < δ) :
    ∃ d ≥ k, ∀ D ≥ (1:ℝ), ∀ᶠ j : ℕ in atTop,
    ∀ (T : Panel A) (g : T.Test → X → Direction) (x : X) (q : T.Test → ℝ)
      (hg : ∀ f, Arm.Graded (g f)) (hq : T.Positive (base ∘ g)) (hp : T.Positive q),
      T.legs.card ≤ j → base ∘ g = q →
      Subword T.atoms (fun o => q (T.joint o)) T.legs (T.score q) B →
      (∀ i ∈ T.legs, (∑ o ∈ T.atoms, q (T.joint o) *
        (if C₀ < |T.score q o i| then 1 else 0)) ≤ exp (-c*j)) →
      let U := T.ordinary g q hg hq hp
      (∀ i ∈ U.legs.insertNone, ∑ o ∈ U.atoms, U.q o *
        Profile.gauge U d x o i ^ (Profile.degree d*(4*d)) ≤ D * exp (charge c/3*j)) →
      Directional T g x k (Arm.test α k j) C₀ δ (charge c) B j := by
  obtain ⟨d,hk,ht⟩ := rare (C₀ := C₀) k hc ha hd
  refine ⟨d,hk,fun D hD => ?_⟩
  filter_upwards [ht,panel_moment (A := A) (X := X) k d hc hD hk]
    with j h₁ h₂ T g x q hg hq hp hl he hs ho U hh i hi
  have hm := h₂ T g x q hg hq hp hl hh
  have hu := h₁ (U.table x) hl hm (panel_overflow T g x q hg hq hp he ho)
  have hr : Arm.test α k j ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
  have hh' := ((smaller (U.table x) (Nat.mul_le_mul_left 4 hk)).trans hm).trans
    (le_self_pow₀ (one_le_exp_iff.mpr (mul_nonneg (charge_pos hc).le (Nat.cast_nonneg _)))
      (by decide : 4 ≠ 0))
  have ht' := marked_cost (U.table x) hB (panel_subword T g x q hg hq hp he hs)
    (exp_pos _).le (exp_pos _).le (exp_pos _).le hr hu hh' hi
  refine le_trans (le_of_eq (sum_congr rfl fun o h => ?_)) (ht'.trans_eq ?_)
  · rw [weighted T g x q hg hq hp o h]
    rfl
  rw [← exp_add,show -(2*charge c)*j+charge c*j = -charge c*j by ring,defect]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
