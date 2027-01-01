module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only geometric growth is needed on each pair of successive meshes. The initial constant may depend on the first finite mesh. -/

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
variable [TopologicalSpace.SeparableSpace H]

variable {F J : H → ℝ}

structure Face (G : Ground H) (y : H) (s u : ℝ) (c : ℂ) (b δ i o a : ℝ)
    (B : VonNeumannAlgebra H) (F : H → ℝ) : Prop where
  grid : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (D : ι → Set ℂ) (g : Finset (Finset ι) → ℝ),
      Fixture (placed (planeNet G.net) s) y G.vacuum u c b δ i o a D g ∧
      F = form (placed (planeNet G.net) s) G.vacuum u a (ball c b) (ring c i o) D
  balls : ∀ p ∈ ring c i o, placed (planeNet G.net) s (ball p (2*(a/8))) ≤ B

theorem faces (m : State G y s) (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1)
    (ho : Reading.Ordinary W y G.vacuum u) (j : Pair W u c b δ i o) (ht : 0 < t)
    (h : Window.Room W T₁ B) :
    ∀ᶠ n in atTop, ∃ F, Face G y s u c b δ i o (step t n) B F := by
  filter_upwards [((Dyadic.tends ht).mono_right nhdsWithin_le_nhds).eventually_lt_const
    (half_pos j.step),Reservoir.room h ht] with n hn hh
  obtain ⟨κ,hκ,hκ',D,l,w⟩ := Window.fixture m hΩ hy ho j (Dyadic.pos ht n) (by linarith only [hn])
  exact ⟨_,⟨κ,hκ,hκ',D,l,w,rfl⟩,hh⟩

theorem Face.test (h : Face G y s u c b δ i o a B F)
    (m : State G y s) (hr : Read.Dyadic.Regional G) (hi : W (envelope u) ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ Fast.Test B G.vacuum F C 31 := by
  obtain ⟨_,_,_,_,_,w,rfl⟩ := h.grid
  exact Survey.test m hr w hi h.balls

theorem Face.sample (h : Face G y s u c b δ i o a B F)
    (m : State G y s) (hd : Read.Dyadic.Detects W G.vacuum)
    (hy : Y ∈ B.commutant) (hx : ‖Y G.vacuum‖ = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (D : ι → Set ℂ) (g : Finset (Finset ι) → ℝ),
      Measurement W (Y G.vacuum) G.vacuum u a E₁ T₁ D g ∧
      F (Y G.vacuum) = Window.read u a E₁ D g := by
  obtain ⟨κ,hκ,hκ',D,_,w,rfl⟩ := h.grid
  obtain ⟨g,hg⟩ := measure w h.balls hd (Reading.Detects.placed m.vacuum m.scale) ⟨Y,hy,rfl⟩
  rw [ray_unit hx] at hg
  exact ⟨κ,hκ,hκ',D,g,hg,unit hg⟩

theorem adjacent (m : State G y s) (hd : Read.Dyadic.Detects W G.vacuum)
    (ht : 0 < t) (hC : Refinement.Length E₁ C)
    (h : Face G y s u c b δ i o (step t n) B F)
    (h' : Face G y s u c b δ i o (step t (n+1)) B J)
    (hr : 1 ≤ r) (hy : Y ∈ B.commutant) (hx : ‖Y G.vacuum‖ = 1)
    (hs : Rate W (Y G.vacuum) G.vacuum (envelope u) E₁ T₁ (step t n)
      (step t (n+1)) (estimate (step t (n+1)) r)) :
    |F (Y G.vacuum)-J (Y G.vacuum)| ≤ (C*multiplier 40 40*8/t^2)*4^n*r^31 := by
  obtain ⟨_,_,_,_,_,hf,he⟩ := h.sample m hd hy hx
  obtain ⟨_,_,_,_,_,hg,he'⟩ := h'.sample m hd hy hx
  have h₁ := Dyadic.pos ht n
  have h₂ := Dyadic.pos ht (n+1)
  have hh := Dyadic.half t n
  have hm : step t (n+1) ≤ step t n := by linarith only [h₁,hh]
  have ha := Window.prepared hd (div_pos h₂ (by norm_num : (0:ℝ)<8))
    (fun p hp => anti (h'.balls p hp) hy) hx
  have hi := Window.price m hf hg
    (by rw [min_eq_right (div_le_div_of_nonneg_right hm (by norm_num))]; exact ha)
    (by linarith only [hh]) (by linarith only [hm,h₁]) hC
    (by unfold estimate; positivity) hs
  rw [min_eq_right hm] at hi
  rw [he,he']
  refine ((le_div_iff₀ h₂).mpr hi).trans_eq ?_
  rw [estimate,hh,step,show (4:ℝ)^n=(2^n:ℝ)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey
end
