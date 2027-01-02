module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For an arbitrary common finite survey, the entire discrepancy from the limiting edge is measured by the summable refinement tail on the projected magnetic sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy

open Set Metric Filter
open Refined.Cell (envelope)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Cap.Window (Measurement)
open Cap.Reservoir (Charts)
open Cap.Pass (coefficient)
open Section (charge)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {y Ω : H}
    {B : VonNeumannAlgebra H} {U : Motion H}
    {K : Submodule ℂ H} {s a b r u C q l A R t γ κ : ℝ}
    {N S T E : Set ℂ} {p : ℂ} {n j m : ℕ}
variable [TopologicalSpace.SeparableSpace H] {F : H → ℝ} {o : ℝ}
    {i : Cyclic B G.vacuum} {i' : Cyclic B.commutant G.vacuum}
local notation "P" => placed (planeNet G.net) s
local notation "T₀" => Window.ring p l o
local notation "E₀" => ball p b


theorem sample {β : Type} (h : Survey.Face G y s κ p b a l o (step t n) B F)
    (g : Read.Dyadic.Detects P G.vacuum) (hi : P T₀ ≤ B)
    {x z : β → H} (hp : ∀ k, Quarter.Pairs i i' (x k) (z k) 1) (hx : ∀ k, ‖x k‖ = 1) :
    Signal.Sample P x G.vacuum κ t E₀ T₀ n (F ∘ x) := by
  obtain ⟨ι,h₁,h₂,D,_,w,rfl⟩ := h.grid
  choose L hL using fun k => Match.measure w.mesh w.disk w.belt w.margin g h.balls hi
    (hx k) (hp k)
  exact ⟨ι,h₁,h₂,D,L,hL,fun k => Survey.unit (hL k)⟩

theorem estimate {d : ℕ → ℝ} {j : ℕ}
    (h : Signal.Forecast P G.vacuum U K i i' κ t E₀ T₀ n d)
    (hs : Summable (fun k => d k / min (step t k) (step t (k+1))))
    (m : State G y s) (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1)
    (ho : Reading.Ordinary P y G.vacuum κ) (g : Read.Dyadic.Detects P G.vacuum)
    (ht : 0 < t) (hl : Refinement.Length E₀ A) (hi : P T₀ ≤ B)
    (hP : Pair P κ p b (step t j) l o) (hn : j+7 ≤ n)
    (hF : Survey.Face G y s κ p b (step t j) l o (step t n) B F)
    (hC : 0 ≤ C) (he : Reservoir.tail A t n d ≤ C) :
    Signal.Estimate i i' U K (fun x => Window.mass P G.vacuum κ (step t) E₀ T₀ x - F x) C := by
  intro β inst x z c hp hx hz
  cases isEmpty_or_nonempty β with
  | inl hh => rw [Finset.sum_of_isEmpty,abs_zero]; positivity
  | inr hh =>
    have hu : ∀ m' ≥ n, ∃ v, Signal.Sample P x G.vacuum κ t E₀ T₀ m' v := by
      intro m' hm'
      have h₀ := Dyadic.pos ht m'
      have hd : 2 * step t m' ≤ step t j :=
        by linarith only [finer ht (hn.trans hm'),h₀]
      obtain ⟨ι,h₁,h₂,D,_,w⟩ := Window.fixture m hΩ hy ho hP h₀ hd
      choose L hL using fun k => Match.measure w.mesh w.disk w.belt w.margin g
        (h m' hm').1 hi (hx k) (hp k)
      exact ⟨fun k => Window.read κ (step t m') E₀ D (L k),ι,h₁,h₂,D,L,hL,fun _ => rfl⟩
    have hh' := h.tail m hl g hi hs c hp hx hz hu (sample hF g hi hp hx)
    have hv (k : β) := Window.mass_unit (M := P) (Ω := G.vacuum) (κ := κ)
      (step := step t) (E := E₀) (T := T₀) (hx k)
    simp only [hv,mul_sub,Finset.sum_sub_distrib]
    rw [abs_sub_comm,mul_comm C]
    exact hh'.trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
