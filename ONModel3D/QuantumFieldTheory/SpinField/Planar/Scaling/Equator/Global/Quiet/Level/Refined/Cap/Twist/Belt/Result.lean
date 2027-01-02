module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single finite reading is a polynomial test on both sides of every sufficiently narrow annulus. Its coefficient grows at most exponentially in the refinement index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth fee Polynomial Affine)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open Refined.Surface (State)
open Cap.Window (Measurement Fixture ring)
open Cap.Passage (Stream)
open Cap.Local (ray ray_unit ray_spec)
open scoped InnerProductSpace ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z v : H} {X : ℕ → H} {G : Ground H} {B : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {M : Set ℂ → VonNeumannAlgebra H} {E T : Set ℂ}
    {s u a b d δ i o C t : ℝ} {c : ℂ} {D : ι → Set ℂ}
    {f g : Finset (Finset ι) → ℝ}

local notation "W" => placed (planeNet G.net) s
local notation "E₀" => ball c b
local notation "T₀" => ring c i o

open Refined.Congruence (Catalog straight list)
open Refined.Dyadic (step)
open Atlas (borders)
variable {P V R : ℝ} {K : Finset (ℂ × ℝ)}
variable [TopologicalSpace.SeparableSpace H]

theorem growth (m : State G y s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum u)
    (ht : t ∈ Ioo (1:ℝ) 2) (hTarget : Target W u c b) (ha : Select.Aligned u t E₀) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ᶠ N in atTop, ∀ i o, Pair W u c b (step t N) i o →
      ∀ r ∈ Ioo (0:ℝ) 1, 128*step t N ≤ b-b*r → ∀ n : ℕ, N+2 ≤ n →
      ∃ F, Survey.Face G y s u c b (step t N) i o (step t n) (W (ball c (b/r))) F ∧
        Survey.Face G y s u c b (step t N) i o (step t n) (W (ball c (b*r))).commutant F ∧
        Fast.Test (W (ball c (b/r))) G.vacuum F (P^n) 31 ∧
        Fast.Test (W (ball c (b*r))).commutant G.vacuum F (P^n) 31 := by
  obtain ⟨P,hP,hg⟩ := scale m hr hΩ hy ho ht hTarget ha
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp hg
  have ht' := zero_lt_one.trans ht.1
  have hh := (Dyadic.tends ht').mono_right nhdsWithin_le_nhds
  refine ⟨P,hP,?_⟩
  filter_upwards [eventually_ge_atTop N₀,hh.eventually_lt_const (show (0:ℝ) < 1/64 by norm_num)]
    with N hN hs i o hp r hr hδ n hn
  have ha' := Cost.scale ht' hn
  have hb : 128*step t N ≤ b :=
    hδ.trans (sub_le_self b (mul_pos hTarget.positive hr.1).le)
  obtain ⟨F,hF⟩ := h₀ n (by omega) _ _ _ hp (by linarith only [hs]) hb ha'
  obtain ⟨h₁,h₂⟩ := Local.room (m.net.placed m.scale) hp hr hδ ha'
  exact ⟨F,(hF _ h₁).1,(hF _ h₂).1,(hF _ h₁).2,(hF _ h₂).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt
end
