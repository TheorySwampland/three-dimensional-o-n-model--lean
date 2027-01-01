module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reservoir.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Affine
import Mathlib.Tactic.Linarith

/-! Uniform approximation on one common partition, chosen
independently of the normalized exterior preparation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reservoir

open Set Filter Metric
open Refined.Cell (envelope)
open Refined.Dyadic (step)
open Cap.Window (Atoms Measurement read edge Plan Series ring)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {G : Ground H} {U : Motion H}
    {K : Submodule ℂ H} {B : VonNeumannAlgebra H} {E T : Set ℂ}
    {q κ t s r b δ i o : ℝ} {c : ℂ} {N : ℕ} {d : ℕ → ℝ}

local notation "P" => placed (planeNet G.net) s
local notation "T₀" => ring c i o
local notation "E₀" => ball c b

variable [TopologicalSpace.SeparableSpace H]

theorem Charts.scale (f : Charts P G.vacuum U K q) (a : Window.Room P T₀ B)
    (u : Cyclic B G.vacuum) (v : Cyclic B.commutant G.vacuum)
    (hb : conjugate U B = B) (g : Read.Dyadic.Detects P G.vacuum)
    (m : State G x s) (hx : ‖x‖ = 1) (ho : Reading.Ordinary P x G.vacuum κ)
    (j : Pair P κ c b δ i o) (ht : 0 < t) (h : Select.Aligned κ t E₀) :
    ∀ᶠ n in atTop, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (D : ι → Set ℂ) (w : Finset (Finset ι) → ℝ) (C : ℝ), 0 ≤ C ∧
      Window.Fixture P x G.vacuum κ c b δ i o (step t n) D w ∧
      ∀ Y ∈ B.commutant, ‖Y G.vacuum‖ = 1 → star Y (Y G.vacuum) ∈ K →
        ∃ l, Measurement P (Y G.vacuum) G.vacuum κ (step t n) E₀ T₀ D l ∧
          |Window.read κ (step t n) E₀ D l - edge P (Y G.vacuum) G.vacuum κ (step t) E₀ T₀| ≤
            ‖Gap.average u v U Y‖ * C := by
  obtain ⟨d,_,hd⟩ := f.schedule a u v hb (Gap.nonempty j) g ht j.target.ratio h
  have he := Circles.ball c j.target.positive
  obtain ⟨C,_,hC⟩ := Refinement.length_exists he
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((Dyadic.tends ht).mono_right nhdsWithin_le_nhds).eventually_lt_const (half_pos j.step))
  have hw (n : ℕ) (hn : N ≤ n) :=
    Window.fixture m f.vacuum hx ho j (Dyadic.pos ht n) (by linarith only [hN n hn])
  filter_upwards [hd,eventually_ge_atTop N] with n hh hn
  obtain ⟨ι,h₁,h₂,D,w,k⟩ := hw n hn
  refine ⟨ι,h₁,h₂,D,w,|tail C t n d|,abs_nonneg _,k,fun Y hy hz hK => ?_⟩
  have hs := hh Y hy hz hK
  have hv (l : ℕ) := Window.detected (Reading.Detects.placed m.vacuum m.scale) T₀
    (div_pos (Dyadic.pos ht l) (by norm_num : (0:ℝ) < 8))
  obtain ⟨l,hl⟩ := Window.fit k.mesh k.disk k.belt k.margin hz (hs.atoms n le_rfl) (hv n)
  refine ⟨l,hl,le_trans (hs.tail m he hC ?_ ⟨ι,h₁,h₂,D,l,hl,rfl⟩)
    (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _))⟩
  intro p hp
  obtain ⟨γ,h₃,h₄,L,_,k'⟩ := hw p (hn.trans hp)
  obtain ⟨z,hz'⟩ := Window.fit k'.mesh k'.disk k'.belt k'.margin hz (hs.atoms p hp) (hv p)
  exact ⟨_,γ,h₃,h₄,L,z,hz',rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reservoir
end
