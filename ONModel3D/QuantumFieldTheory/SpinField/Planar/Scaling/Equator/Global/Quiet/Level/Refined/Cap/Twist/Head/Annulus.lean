module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Dyadic.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For radii in a fixed compact subinterval of positive radii, a gap proportional to the dyadic step suffices for one geometric bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Cut (outer)
open Refined.Blend (Growth)
open scoped Topology ENNReal Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {P Q R X L B : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {p c : ℂ} {s t a b r i o d C ε : ℝ}

local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

open Refined.Dyadic (step)

def Annulus (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (c : ℂ) (l u d C : ℝ) : Prop :=
  ∀ ⦃b r : ℝ⦄, l ≤ b → b ≤ u → b+d ≤ r →
    Price (M (ball c r)) Ω (M (ball c r)).commutant (M (ball c b)) C

variable [TopologicalSpace.SeparableSpace H]

theorem annulus (hm : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (c : ℂ) {l a : ℝ} (hl : 0 < l) (u : ℝ) (ha : 0 < a) (ht : 0 < t) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ᶠ n in atTop, ∃ C : ℝ, 0 ≤ C ∧ 6*C+14 ≤ Z^n ∧
      Annulus M₀ G.vacuum c l u (a*step t n) C := by
  let s := 1 + ‖c‖ + |u|
  have hs : 0 < s := by unfold s; positivity
  have hs₁ : ‖c‖ ≤ s := by unfold s; linarith only [abs_nonneg u]
  have hs₂ : u ≤ s := by unfold s; linarith only [le_abs_self u,norm_nonneg c]
  have hd := (Read.Dyadic.detects hm hc hr).placed hs
  obtain ⟨ε,K,he,hK,h⟩ := local_price (hm.placed hs) hd
  let v := a*t/(100*s)
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨Z,hZ,hg⟩ := geometric hK.le hv
  have ht' := (Dyadic.tends hv).mono_right nhdsWithin_le_nhds
  have hlim : Tendsto (fun n => (step v n)^4*s) atTop (𝓝 0) := by
    simpa using (ht'.pow 4).mul_const s
  refine ⟨Z,hZ,?_⟩
  filter_upwards [eventually_ge_atTop 1,ht'.eventually_lt_const he,
    ht'.eventually_le_const zero_lt_one,hlim.eventually_le_const hl] with n hn hε h₁ h₂
  refine ⟨cost K (step v n),cost_nonneg hK.le _,hg n hn h₁,?_⟩
  intro b r hb hb' hr'
  have hx : 100*step v n*s = a*step t n := by
    unfold step v
    field_simp
  exact scaled hm hc hs hK.le h ⟨Dyadic.pos hv n,hε⟩ h₁ hs₁ (h₂.trans hb)
    (hb'.trans hs₂) (by rwa [hx])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
