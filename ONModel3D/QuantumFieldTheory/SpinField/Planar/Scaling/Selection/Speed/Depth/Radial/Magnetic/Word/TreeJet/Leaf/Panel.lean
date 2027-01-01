module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Individual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the clipped and unclipped joint experiments in one probability table. -/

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

def reduced (k : ℕ) (r C₀ δ : ℝ) : Direction :=
  ∑ o ∈ T.atoms, g (T.joint o) x * ∏ i ∈ T.legs, clip k r C₀ δ (T.leg g o i x)

def Close (k : ℕ) (r C₀ δ c B : ℝ) (j : ℕ) : Prop :=
  testNorm k r (reduced T g x k r C₀ δ - T.series g x) ≤
    exp (-c*j) * ((k+1:ℝ)*(2*B))^(T.legs.card+1) ∧
  ∀ i ∈ T.legs, ∑ o ∈ T.atoms, q (T.joint o) *
    |coeff 0 (clip k r C₀ δ (T.leg g o i x)) - coeff 0 (T.leg g o i x)| ≤ exp (-c*j)*B

theorem reduced_eq :
    evaluate (t₀) (cut (t₀) k r C₀ δ) = reduced T g x k r C₀ δ := by
  refine sum_congr rfl fun o ho => ?_
  have h : base (g (T.joint o)) ≠ 0 := (hq.joint o ho).ne'
  change C (base (g (T.joint o))) * (Profile.unitSeries (g (T.joint o)) x *
    ∏ i ∈ T.legs, clip k r C₀ δ (T.leg g o i x)) = _
  rw [Profile.unitSeries,ite_eq_right h,← mul_assoc,← mul_assoc,← map_mul,
    mul_inv_cancel₀ h,map_one,one_mul]

theorem series_eq :
    evaluate (t₀) (fun o i => ((t₀).leg o i).f) = T.series g x :=
  congrFun (T.ordinary_eq g q hg hq hp) x

theorem panel_individual {D : ℝ} (h : ∀ i ∈ (W).legs.insertNone,
      ∑ o ∈ (W).atoms, (W).q o * Profile.gauge W d x o i ^ (Profile.degree d*(4*d)) ≤ D)
    {l : ℕ} (hl : l ≤ d) :
    (t₀).Individual 1 l (4*d) (Profile.rootCost d ^ (Profile.degree d*(4*d)) * D) :=
  Profile.individual W hl 1 x (4*d) (by simpa only [one_pow,one_smul] using h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
