module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Atlas.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Local.Coarser
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Compare the original reading with the common auxiliary one at a price independent of both annulus cuts and both observing algebras. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Atlas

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
open Refined.Boundary (multiplier)
variable {R : ℝ} {K : Finset (ℂ × ℝ)}
def Bill (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (u : ℝ) (c : ℂ)
    (b a C R : ℝ) (K : Finset (ℂ × ℝ)) : Prop :=
  ∀ (δ i o : ℝ) (B : VonNeumannAlgebra H),
      Pair M u c b δ i o → Local.Room M (ring c i o) B a →
      ∀ d ∈ Icc a (2*a), Catalog a R (list K straight a d) →
      ∀ r : ℝ, 1 ≤ r → ∀ Y ∈ B.commutant, ‖Y‖ ≤ Real.exp r → ‖Y Ω‖ = 1 →
      ∀ {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ} {f : Finset (Finset ι) → ℝ},
      Measurement M (Y Ω) Ω u a (ball c b) (ring c i o) D f →
      Measurement M (Y Ω) Ω u d (ball c b) (ring c i o) D f →
      |Window.read u a (ball c b) D f - Window.read u d (ball c b) D f| ≤
        (C * multiplier 40 40 * 2) * (1/a)^2 * r^31

variable [TopologicalSpace.SeparableSpace H]

theorem compare (m : State G y s) (hΩ : ‖G.vacuum‖ = 1)
    (h : Read.Dyadic.Detects W G.vacuum)
    (hk : u ∈ Ioo (1:ℝ) 2) (h₀ : Dyadic.Original (envelope u) E₀ K)
    (hR : 12 ≤ R) (hl : Refinement.Length E₀ C) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Bill W G.vacuum u c b a C R K := by
  have hm := m.net.placed m.scale
  filter_upwards [rate hm hΩ h hk h₀ hR] with a ha δ i o B hp hw d hd hg r hr Y hy hn hx ι _ _ D f w z
  have h₁ := ha _ _ (Cap.Gap.nonempty hp) hw _ hd hg _ hr _ hy hn hx
  have h₂ : Window.Atoms W (Y G.vacuum) (ring c i o) (min (a/8) (d/8)) := by
    rw [min_eq_left (by linarith only [hd.1] : a/8 ≤ d/8)]
    exact Window.prepared h (by linarith only [w.step])
      (fun p hp => anti (hw.balls hm w.step p hp) hy) hx
  have hs := w.step
  have h₃ := Window.price m w z h₂ (by linarith only [hd.1,hs]) hd.2 hl
    (by positivity : 0 ≤ 2/a*r^31) h₁
  rw [min_eq_left hd.1] at h₃
  refine (le_div_iff₀ hs).mpr h₃ |>.trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Atlas
end
