module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reservoir.Scale
import Mathlib.Tactic.Ring

/-! One common partition for all the states at each scale. -/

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

def Sample (M : Set ℂ → VonNeumannAlgebra H) (x : β → H) (Ω : H) (u t : ℝ) (E T : Set ℂ)
    (n : ℕ) (y : β → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (D : ι → Set ℂ) (f : β → Finset (Finset ι) → ℝ),
      (∀ i, Measurement M (x i) Ω u (step t n) E T D (f i)) ∧
        ∀ i, y i = Window.read u (step t n) E D (f i)

omit [Fintype β] in
theorem Sample.series (hv : ∀ n ≥ N₀, Sample M x Ω u t E T n (v₀ n)) (i : β) :
    Series M (x i) Ω u (step t) E T (fun n => v₀ n i) := by
  filter_upwards [eventually_ge_atTop N₀] with n hn
  obtain ⟨ι,h₁,h₂,D,f,m,he⟩ := hv n hn
  exact ⟨ι,h₁,h₂,D,f i,m i,he i⟩

def Forecast (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (U : Motion H) (K : Submodule ℂ H)
    (i : Cyclic B Ω) (j : Cyclic B.commutant Ω) (u t : ℝ) (E T : Set ℂ)
    (N : ℕ) (d : ℕ → ℝ) : Prop :=
  ∀ n ≥ N, (∀ p ∈ T, M (ball p (2*(step t n/8))) ≤ B) ∧
    ∀ {β : Type} [Fintype β] {x z : β → H} (c : β → ℝ),
      (∀ k, Quarter.Pairs i j (x k) (z k) 1) → (∀ k, ‖x k‖ = 1) → (∀ k, z k ∈ K) →
      step t n ≤ 2*step t (n+1) ∧ step t (n+1) ≤ 2*step t n ∧
      0 ≤ ‖Scalar.center Ω U (total c z)‖ * d n ∧
      Rate c M x Ω (envelope u) E T (step t n) (step t (n+1))
        (‖Scalar.center Ω U (total c z)‖ * d n)

variable [TopologicalSpace.SeparableSpace H]
    {i : Cyclic B G.vacuum} {j : Cyclic B.commutant G.vacuum}

theorem Forecast.diff [Nonempty β] (h : Forecast P G.vacuum U K i j u t E T N₀ d)
    (m : State G y s) (hl : Refinement.Length E C)
    (g : Read.Dyadic.Detects P G.vacuum) (hi : P T ≤ B)
    (c : β → ℝ) (hp : ∀ k, Quarter.Pairs i j (x k) (z k) 1)
    (hx : ∀ k, ‖x k‖ = 1) (hz : ∀ k, z k ∈ K)
    (hn : N₀ ≤ n) {a b : β → ℝ}
    (ha : Sample P x G.vacuum u t E T n a)
    (hb : Sample P x G.vacuum u t E T (n+1) b) :
    dist (∑ k, c k * a k) (∑ k, c k * b k) ≤ ‖Scalar.center G.vacuum U (total c z)‖ *
      (C * Boundary.multiplier 40 40 * (d n / min (step t n) (step t (n+1)))) := by
  obtain ⟨_,_,_,_,_,l,hl'⟩ := ha
  obtain ⟨_,_,_,_,_,r,hr'⟩ := hb
  have hh : ∀ p ∈ T, P (ball p (2*min (step t n/8) (step t (n+1)/8))) ≤ B := by
    rcases le_total (step t n/8) (step t (n+1)/8) with h₁|h₁
    · rw [min_eq_left h₁]
      exact (h n hn).1
    rw [min_eq_right h₁]
    exact (h _ (Nat.le_succ_of_le hn)).1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (h n hn).2 c hp hx hz
  simp only [Real.dist_eq,hl',hr']
  rw [← mul_div_assoc,← mul_div_assoc]
  obtain ⟨k⟩ := ‹Nonempty β›
  apply (le_div_iff₀ (lt_min (l k).step (r k).step)).mpr
  exact (price m l r g hi hh hp h₁ h₂ hl h₃ h₄).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
end
