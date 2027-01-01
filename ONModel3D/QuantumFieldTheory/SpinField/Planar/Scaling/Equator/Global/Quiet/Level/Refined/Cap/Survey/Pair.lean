module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Value
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! On a cut between two atoms only the logarithm of the preparation norm enters the fixed cost. -/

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

variable {κ : Type} [DecidableEq κ] [Fintype κ] {J : Finset κ → VonNeumannAlgebra H}
    {S N A L : Finset κ} {test : κ → κ → Prop} {l : Finset κ → ℝ}

theorem pair (m : Parity.Bounded J Ω) (hS : J S ≤ B)
    (h : Cut test (· ⊆ S) N A L)
    (hg : Growth B Ω (J N) (J L) (J A) C 30) (hc : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℝ, 1 ≤ r → ∀ Y ∈ B.commutant,
      ‖Y‖ ≤ Real.exp r → ‖Y Ω‖ = 1 → ∀ f, Restricted J (Y Ω) Ω test S f →
        |four f N A L| ≤ D * r^31 := by
  have hΩ := m.vacuum.unit
  have hi : join (join (J N) (J L)) (J A) ≤ B := by
    rw [← m.union,← m.union,Finset.union_assoc,Finset.union_comm L A,← Finset.union_assoc]
    exact (m.mono h.valid).trans hS
  have hb := hg.polynomial hΩ hc hi
  let F := fee (J N) (J L) (J A) Ω
  refine ⟨C+8+|F Ω|,by positivity,fun r hr Y hy hn hx f t => ?_⟩
  have hz : F Ω = (observed J Ω N A L).toReal := by
    simp only [F,fee,Form.conditional,Form.information,Read.Mix.direction_unit hΩ,
      hΩ,one_pow,one_mul,Blend.vacuum_reading _ hΩ,add_zero,sub_zero,observed,m.union]
  rw [(t.prism (Window.tested hΩ ⟨Y,anti hS hy,rfl⟩)).reads h,hx,one_pow,one_mul,← hz,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hb r hr Y hy hn hx)
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hr)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey
end
