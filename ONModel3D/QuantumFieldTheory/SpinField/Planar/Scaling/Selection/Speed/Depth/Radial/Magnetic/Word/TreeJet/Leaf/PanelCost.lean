module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Panel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Panel costs pay all necessary moments after the order has been chosen. -/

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

variable {c B D α : ℝ}

theorem panel_moment (k d : ℕ) (hc : 0 < c) (hD : 1 ≤ D) (hd : k ≤ d) :
    ∀ᶠ j : ℕ in atTop, ∀ (T : Panel A) (g : T.Test → X → Direction) (x : X) (q : T.Test → ℝ)
      (hg : ∀ f, Arm.Graded (g f)) (hq : T.Positive (base ∘ g)) (hp : T.Positive q),
      T.legs.card ≤ j →
      let W' := T.ordinary g q hg hq hp
      (∀ i ∈ W'.legs.insertNone, ∑ o ∈ W'.atoms, W'.q o *
        Profile.gauge W' d x o i ^ (Profile.degree d*(4*d)) ≤ D * exp (charge c/3*j)) →
      (W'.table x).moment k 1 (4*d) ≤ exp (charge c*j) := by
  have hr : 1 ≤ Profile.rootCost d := (by norm_num : (1:ℝ) ≤ 4).trans (Profile.four_le d)
  filter_upwards [budget k (4*d) (charge_pos hc)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr (n := Profile.degree d*(4*d))) hD)]
      with j hj T g x q hg hq hp hl W' hh
  refine hj (W'.table x) hl fun i hi => ?_
  rw [mul_assoc]
  exact panel_individual T g x q hg hq hp hh (hi.trans hd)

theorem panel_subword (h : base ∘ g = q)
    (hs : Subword T.atoms (fun o => q (T.joint o)) T.legs (T.score q) B) :
    Subword (t₀).atoms (t₀).q (t₀).legs (fun o i => |coeff 0 ((t₀).leg o i).f|) B := by
  change Subword T.atoms (fun o => (base ∘ g) (T.joint o)) T.legs
    (fun o i => |coeff 0 ((t₀).leg o i).f|) B
  simp only [T.start_score g q hg hq hp x,h]
  exact hs.absolute

theorem panel_overflow (h : base ∘ g = q)
    (he : ∀ i ∈ T.legs, (∑ o ∈ T.atoms, q (T.joint o) *
      (if C₀ < |T.score q o i| then 1 else 0)) ≤ y) :
    ∀ i ∈ (t₀).legs, ∑ o ∈ (t₀).atoms, (t₀).q o * large (t₀) C₀ o i ≤ y := by
  change ∀ i ∈ T.legs, ∑ o ∈ T.atoms, (base ∘ g) (T.joint o) * large (t₀) C₀ o i ≤ y
  simp only [large,T.start_score g q hg hq hp x,h]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
