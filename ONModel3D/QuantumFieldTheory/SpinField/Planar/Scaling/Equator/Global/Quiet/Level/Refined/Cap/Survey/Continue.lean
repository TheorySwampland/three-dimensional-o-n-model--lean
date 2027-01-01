module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Front
import Mathlib.Tactic.Linarith

/-! Equality on a distant open arc determines the interior reading at the other end of the compact path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey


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

local notation "E₁" => ball c b
local notation "T₁" => ring c i o

open Refined.Dyadic (step)
open Refined.Section (charge)
open Refined.Boundary (multiplier multiplier_pos)
variable {N S L : Set ℂ} {p : ℂ} {A R r : ℝ} {n : ℕ} {Y : H →L[ℂ] H}
variable {U : Set ℝ} {Z : ℝ → H} {ε γ : ℝ}

variable [TopologicalSpace.SeparableSpace H]

theorem along (m : State G y s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum u)
    (j : Pair W u c b δ i o) (ht : 0 < t) (ha : Select.Aligned u t E₁)
    (hb : Window.Room W (envelope u) B) {q : ℝ} (hl : a < q)
    (hZ : ∀ z ∈ Ioc a q, AnalyticAt ℝ Z z ∧ ∃ U ∈ 𝓝 z,
      Uniform W G.vacuum Z U ∧ ∃ A : ℝ, ∀ r ∈ U, Fast.Ready B G.vacuum (Z r) A)
    (φ : ℝ → ℝ) (hφ : ∀ z ∈ Ioc a q, AnalyticAt ℝ φ z)
    (he : ∀ᶠ z in 𝓝[>] a, φ z = Window.innerForm W G.vacuum u (step t) c b i o (Z z)) :
    φ q = Window.innerForm W G.vacuum u (step t) c b i o (Z q) := by
  let F := fun z => Window.front W (Z z) G.vacuum c b i o
  let H := fun z => Window.mass W G.vacuum u (step t) E₁ T₁ (Z z)
  obtain ⟨_,hF⟩ := front m hr hΩ hy ho j hb.inside
  have h₁ (z : ℝ) (hz : z ∈ Ioc a q) : Difference.Rapid (φ-F-H) z := by
    obtain ⟨h₀,U,hu,hd,D,hp⟩ := hZ z hz
    have hf := (steady hF hp hu).criterion.rapid h₀
    have hh := (criterion m hr hΩ hy ho j ht ha hb hd hp hu).criterion.rapid h₀
    exact ((Difference.analytic (hφ z hz)).sub hf).sub hh
  have h₂ : ∀ᶠ z in 𝓝[>] a, (φ-F-H) z = 0 := by
    filter_upwards [he] with z hz
    change φ z = F z + H z at hz
    rw [Pi.sub_apply,Pi.sub_apply,hz,add_sub_cancel_left,sub_self]
  have h₃ := Difference.through h₁ hl h₂
  rw [Pi.sub_apply,Pi.sub_apply] at h₃
  change φ q = F q + H q
  linarith only [h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey
end
