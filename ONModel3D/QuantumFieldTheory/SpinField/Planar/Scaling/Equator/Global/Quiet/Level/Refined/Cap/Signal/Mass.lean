module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Fixed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The full magnetic quarter bound on finite combinations of belt readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal

open Set Metric Filter
open Refined.Cell (tile index Resolves algebra envelope wide sheets Fine)
open Refined.Refinement (Ignores joined combined joined_fine)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Cap.Window (Measurement)
open scoped Topology InnerProductSpace

variable {β ι κ : Type} [Fintype β] [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {E T V : Set ℂ} {D : ι → Set ℂ} {L : κ → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x z : β → H} {c : β → ℝ}
    {y Ω : H} {s a b r u C : ℝ} {B : VonNeumannAlgebra H} {U : Motion H}

open Cap.Reservoir (Charts)
open Cap.Pass (coefficient)
open Section (charge)
open Refined.Dyadic (step)
variable {K : Submodule ℂ H} {q l A R t : ℝ} {N S : Set ℂ} {p : ℂ} {n : ℕ}
    {w : H}

open Cap.Window (Series)
variable {N₀ : ℕ} {d : ℕ → ℝ} {v₀ : ℕ → β → ℝ}

local notation "P" => placed (planeNet G.net) s

variable [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection] {δ o : ℝ}

local notation "T₀" => Window.ring p l o
local notation "E₀" => ball p b


theorem mass (f : Charts P G.vacuum U K q) (a : Window.Room P T₀ B)
    (i : Cyclic B G.vacuum) (j : Cyclic B.commutant G.vacuum)
    (hb : conjugate U B = B) (hK : Nest.Reduces i j K) (g : Read.Dyadic.Detects P G.vacuum)
    (m : State G y s) (hy : ‖y‖ = 1) (ho : Reading.Ordinary P y G.vacuum u)
    (k : Pair P u p b δ l o) (ht : 0 < t) (h : Select.Aligned u t E₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β : Type} [Fintype β] {x z : β → H} (c : β → ℝ),
      (∀ r, Quarter.Pairs i j (x r) (z r) 1) → (∀ r, ‖x r‖ = 1) → (∀ r, z r ∈ K) →
      |∑ r, c r * Window.mass P G.vacuum u (step t) E₀ T₀ (x r)| ≤
        C * ‖Scalar.center G.vacuum U (total c z)‖ := by
  obtain ⟨d,hd,hh⟩ := schedule f a i j hb hK (Gap.nonempty k) g ht k.target.ratio h
  obtain ⟨C,_,hC⟩ := Refinement.length_exists (Circles.ball p k.target.positive)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hh.and
    (((Dyadic.tends ht).mono_right nhdsWithin_le_nhds).eventually_lt_const (half_pos k.step)))
  have hs : Forecast P G.vacuum U K i j u t E₀ T₀ N d := fun n hn => (hN n hn).1
  have hw (n : ℕ) (hn : N ≤ n) :=
    Window.fixture m f.vacuum hy ho k (Dyadic.pos ht n) (by linarith only [(hN n hn).2])
  obtain ⟨ι,h₁,h₂,W,_,w⟩ := hw N le_rfl
  obtain ⟨D,hD,hf⟩ := fixed i j f.fixed hb f.motion g a.inside (hs N le_rfl).1 w.trimmed
  refine ⟨D + |Reservoir.tail C t N d|,by positivity,?_⟩
  intro β inst x z c hp hx hz
  cases isEmpty_or_nonempty β with
  | inl he => rw [Finset.sum_of_isEmpty,abs_zero]; positivity
  | inr he =>
    choose L hL using fun r => Match.measure w.mesh w.disk w.belt w.margin g
      (hs N le_rfl).1 a.inside (hx r) (hp r)
    let V r := Window.read u (step t N) E₀ W (L r)
    have hl := hf c hp hx L hL
    have hv : Sample P x G.vacuum u t E₀ T₀ N V := ⟨ι,h₁,h₂,W,L,hL,fun _ => rfl⟩
    have hu : ∀ n ≥ N, ∃ v, Sample P x G.vacuum u t E₀ T₀ n v := by
      intro n hn
      obtain ⟨γ,h₃,h₄,J,_,w'⟩ := hw n hn
      choose F hF using fun r => Match.measure w'.mesh w'.disk w'.belt w'.margin g
        (hs n hn).1 a.inside (hx r) (hp r)
      exact ⟨fun r => Window.read u (step t n) E₀ J (F r),γ,h₃,h₄,J,F,hF,fun _ => rfl⟩
    have h₀ := (hs.tail m hC g a.inside hd c hp hx hz hu hv).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _))
    rw [abs_sub_comm] at h₀
    have hmass (r : β) := Window.mass_unit (M := P) (Ω := G.vacuum) (κ := u)
      (step := step t) (E := E₀) (T := T₀) (hx r)
    simp only [hmass]
    rw [add_mul,mul_comm |Reservoir.tail C t N d|]
    exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans h₀)).trans
      (add_le_add_left hl _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
end
