module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Limit

/-! One summable tail controls a signed combination before absolute values are taken. -/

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

variable [TopologicalSpace.SeparableSpace H]
    {i : Cyclic B G.vacuum} {j : Cyclic B.commutant G.vacuum}

theorem Forecast.tail (h : Forecast P G.vacuum U K i j u t E T N₀ d)
    (m : State G y s) (hl : Refinement.Length E C)
    (g : Read.Dyadic.Detects P G.vacuum) (hi : P T ≤ B)
    (hd : Summable (fun n => d n / min (step t n) (step t (n+1))))
    [Nonempty β]
    (c : β → ℝ) (hp : ∀ k, Quarter.Pairs i j (x k) (z k) 1)
    (hx : ∀ k, ‖x k‖ = 1) (hz : ∀ k, z k ∈ K)
    (h₁ : ∀ n ≥ N₀, ∃ y, Sample P x G.vacuum u t E T n y)
    {a : β → ℝ} (ha : Sample P x G.vacuum u t E T N₀ a) :
    |(∑ k, c k * a k) - (∑ k, c k * Window.edge P (x k) G.vacuum u (step t) E T)| ≤
      ‖Scalar.center G.vacuum U (total c z)‖ * Reservoir.tail C t N₀ d := by
  classical
  let v (n : ℕ) := if hn : N₀ ≤ n then if n = N₀ then a else (h₁ n hn).choose else 0
  have hv (n : ℕ) (hn : N₀ ≤ n) : Sample P x G.vacuum u t E T n (v n) := by
    unfold v
    rw [dite_eq_left hn]
    split
    · subst n
      exact ha
    exact (h₁ n hn).choose_spec
  let D (k : ℕ) := C * Boundary.multiplier 40 40 *
    (d (k+N₀) / min (step t (k+N₀)) (step t (k+N₀+1)))
  have hD : Summable D := ((summable_nat_add_iff N₀).mpr hd).mul_left _
  let w (n : ℕ) := ∑ k, c k * v n k
  have hb (k : ℕ) : dist (w (k+N₀)) (w (k+1+N₀)) ≤ ‖Scalar.center G.vacuum U (total c z)‖ * D k := by
    rw [Nat.add_right_comm k 1 N₀]
    exact h.diff m hl g hi c hp hx hz (Nat.le_add_left _ _) (hv _ (Nat.le_add_left _ _))
      (hv _ (Nat.le_succ_of_le (Nat.le_add_left _ _)))
  have hw : Tendsto w atTop (𝓝 (∑ k, c k * Window.edge P (x k) G.vacuum u (step t) E T)) :=
    tendsto_finsetSum _ fun k _ =>
      (h.limit m hl g hi hd (hp k) (hx k) (hz k) (Sample.series hv k)).const_mul _
  have he := dist_le_tsum_of_dist_le_of_tendsto₀ _ hb (hD.mul_left _)
    (hw.comp (tendsto_add_atTop_nat N₀))
  simpa only [zero_add,w,show v N₀ = a by simp [v],Real.dist_eq,tsum_mul_left,Reservoir.tail,D] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
end
