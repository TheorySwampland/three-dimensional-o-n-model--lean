module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All facts about one chain of true reports in one structure, and the
evolution of a letter vector which starts at a given level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open Meet.Reading (Hilbert)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

section Shift

variable {A : Type} [Fintype A] {E : Type*} [NormedAddCommGroup E] {ν : ProbabilityMeasure Ω} {m : ℕ}
    {K : Channel (width m) A} {c : Law A} {q : ℕ} {ℓ t u v s : ℕ → ℕ} {U : ℕ → Sensor Ω A} {C η : ℝ}
    {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒳 : Set (Ω → ℝ)} {𝒱 : ℕ → Set (Ω → A → ℝ)} {n : ℕ}

/-- A course may be entered at any level. -/
theorem Course.shift (h : Course ν K c q ℓ t u v s U C η low coef 𝒳 𝒱 n) {a n' : ℕ} (ha : a+n' ≤ n) :
    Course ν K c q (fun l => ℓ (a+l)) (fun l => t (a+l)) (fun l => u (a+l)) (fun l => v (a+l))
      (fun l => s (a+l)) (fun l => U (a+l)) C η (fun l => low (a+l)) (fun l => coef (a+l)) 𝒳
      (fun l => 𝒱 (a+l)) n' where
  steps := ⟨fun l => h.steps.scale (a+l),fun l => h.steps.positive (a+l),fun l => h.steps.larger (a+l),
    fun l => h.steps.spaced (a+l),fun l => h.steps.inside (a+l)⟩
  cells := ⟨fun l => h.cells.next (a+l),fun l => h.cells.grid (a+l),fun l => h.cells.positive (a+l),
    fun l => h.cells.wall (a+l)⟩
  interior := h.interior
  coarse l hl := h.coarse (a+l) (by omega)
  repeated l hl := h.repeated (a+l) (by omega)
  inner l hl := h.inner (a+l) (by omega)
  slack l := h.slack (a+l)
  removal l hl := h.removal (a+l) (by omega)
  change l hl := h.change (a+l) (by omega)
  outward l hl := h.outward (a+l) (by omega)
  shrink l hl := h.shrink (a+l) (by omega)
  hidden l hl := h.hidden (a+l) (by omega)
  private_ l hl := h.private_ (a+l) (by omega)

end Shift

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    {E : Type*} [NormedAddCommGroup E]

/-- One chain of true reports on the levels from zero to `n+1`. The low
functions of index `i` live at level `i+1`. -/
structure Stage (ν : ProbabilityMeasure Ω) (m s n : ℕ) (K : Channel (width m) B) (c : Law B)
    (β : Group3 →* Equiv.Perm B) (ℓ : ℕ → ℕ) (P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i))
    (q : ℕ → Letters B) (κ δ C η : ℝ) (low : ℕ → E → Ω → ℝ) (coef : ℕ → (Ω → ℝ) → E)
    (𝒱 : ℕ → Set (Ω → B → ℝ)) : Prop where
  interior : Mixing.Interior K
  one_le : 1 ≤ s
  le : s ≤ m
  grow : ∀ i, ℓ (i+1) = combine m (ℓ i)
  rule : ∀ i < n+1, ∀ σ, (P (i+1)).read σ = (one (P i) m (Terminal.rule interior)).output.read σ
  central : Central m s (Terminal.rule interior)
  natural : Natural β (Terminal.rule interior)
  covariant : ∀ i, Covariant β (reader (P i))
  continuous : ∀ i j b, Continuous fun σ => ((P i).read σ j).mass b
  reported : ∀ i, Reported ν (q i) (P i) κ δ
  homogeneous : ∀ i, Homogeneous (q i)
  push : ∀ i < n+1, K.push (q i) = q (i+1)
  member : ∀ i (V : Ω → B → ℝ), (∀ b, Continuous fun σ => V σ b) →
    (∀ b, DependsOn (fun σ => V σ b) (box (ℓ (i+1)) : Set Site)) → (∀ σ, ∑ b, V σ b = 0) →
    (∀ a σ b, V (turn a σ) (β a b) = V σ b) → V ∈ 𝒱 i
  course : Course ν K c (17*width m) (fun l => ℓ (l+1)) (fun l => width (ℓ l)) (fun l => width (ℓ l))
    (fun l => m*width (ℓ l)) (fun l => width (ℓ l)*s) (fun l => reader (P (l+1))) C η low coef
    (Even ν) 𝒱 n

variable {ν : ProbabilityMeasure Ω} {m s n : ℕ} {K : Channel (width m) B} {c : Law B}
    {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)}
    {q : ℕ → Letters B} {κ δ C η : ℝ} {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E}
    {𝒱 : ℕ → Set (Ω → B → ℝ)}

/-- The next level, where it exists. -/
def Stage.next (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱) (j : ℕ) :
    Hilbert (q j) →L[ℝ] Hilbert (q (j+1)) :=
  if hj : j < n+1 then advance (h.homogeneous j) (h.reported j).entries_pos (h.push j hj) else 0

theorem Stage.next_eq (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱) {j : ℕ} (hj : j < n+1) :
    h.next j = advance (h.homogeneous j) (h.reported j).entries_pos (h.push j hj) := dite_eq_left hj

variable [NormedSpace ℝ E]

/-- The evolution of a vector from level `a`, with removed coefficients `b`. -/
def Stage.run (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱) (Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i))
    (a : ℕ) (G : Hilbert (q a)) (b : ℕ → E) : ∀ j, Hilbert (q j)
  | 0 => if ha : a = 0 then ha ▸ G else 0
  | j+1 => if ha : a = j+1 then ha ▸ G else h.next j (h.run Λ a G b j-Λ j (b j))

variable (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱) {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}

theorem Stage.run_start (a : ℕ) (G : Hilbert (q a)) (b : ℕ → E) : h.run Λ a G b a = G := by
  cases a with
  | zero => rw [Stage.run,dite_eq_left rfl]
  | succ a => rw [Stage.run,dite_eq_left rfl]

theorem Stage.run_step {a j : ℕ} (hj : a ≤ j) (G : Hilbert (q a)) (b : ℕ → E) :
    h.run Λ a G b (j+1) = h.next j (h.run Λ a G b j-Λ j (b j)) := by
  rw [Stage.run,dite_eq_right (show ¬a = j+1 by omega)]

/-- Linear combinations evolve together. -/
theorem Stage.run_sum {a : ℕ} {I : Type*} (S : Finset I) (G : I → Hilbert (q a)) (b : I → ℕ → E)
    {j : ℕ} (hj : a ≤ j) :
    h.run Λ a (∑ i ∈ S, G i) (fun j => ∑ i ∈ S, b i j) j = ∑ i ∈ S, h.run Λ a (G i) (b i) j := by
  induction j, hj using Nat.le_induction with
  | base => simp only [Stage.run_start]
  | succ j hj ih =>
    simp only [h.run_step hj]
    rw [ih,map_sum,← sum_sub_distrib,map_sum]

/-- Without removal the evolution is the iterated advance. -/
theorem Stage.run_tower {a k : ℕ} (hk : a+k ≤ n+1) (G : Hilbert (q a)) {b : ℕ → E}
    (hb : ∀ j < a+k, b j = 0) :
    h.run Λ a G b (a+k) = advanceTower (q := fun i => q (a+i)) (fun i => h.homogeneous (a+i))
      (fun i => (h.reported (a+i)).entries_pos) G k (fun i hi => h.push (a+i) (by omega)) := by
  induction k with
  | zero => exact h.run_start a G b
  | succ k ih =>
    have h₁ := ih (by omega) fun j hj => hb j (by omega)
    change h.run Λ a G b (a+k+1) = _
    rw [h.run_step (Nat.le_add_right a k),hb (a+k) (by omega),map_zero,sub_zero,h₁,
      h.next_eq (show a+k < n+1 by omega)]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
