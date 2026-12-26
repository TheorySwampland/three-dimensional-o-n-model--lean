module

public import ONModel3D.StatisticalMechanics.Susceptibility.Torus.Background
public import ONModel3D.StatisticalMechanics.Susceptibility.Profile.Separation
public import ONModel3D.StatisticalMechanics.Susceptibility.Profile.Support
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Moment
public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Angle
public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Hat

/-! Three costs from the time-window bound on the unnormalized angular response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Response

open Finset Filter
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (torusKernel fieldKernel)
open Window (level radius gradient)
open Torus (frame)
open scoped Topology

variable {N : ℕ+} {i j k l : Fin N} {D β h ε w v s B C : ℝ} {L : Side} {n a : ℕ}

abbrev volume (L : Side) : ℝ := Fintype.card (Cube L)

theorem volume_pos (L : Side) : 0 < volume L := by
  unfold volume
  exact_mod_cast Fintype.card_pos

def near (n : ℕ) (T : Cube L → Cube L → ℝ) : ℝ :=
  ∑ x, ∑ y, Scale.weight n (Kernel.lift (y-x)) * T x y

def far (n : ℕ) (T : Cube L → Cube L → ℝ) : ℝ :=
  ∑ x, ∑ y, if n < radius (y-x) then T x y ^ 2 else 0

def J (n : ℕ) (K : Cube L → ℝ) : ℝ := ∑ z, Scale.weight n (Kernel.lift z) * K z

def tailSq (n : ℕ) (K : Cube L → ℝ) : ℝ :=
  ∑ z, if n < radius z then K z ^ 2 else 0

def form (b φ : ZMod L.val → ℝ) (T : Cube L → Cube L → ℝ) : ℝ :=
  ∑ x, ∑ y, b (x 0) * b (y 0) * T x y * (φ (x 0) - φ (y 0))^2

/-- The estimate from a time window, before applying the bounds on its three terms. -/
def Good (N : ℕ+) (D B : ℝ) : Prop :=
  ∀ (G : Torus.Data N D) (L : Side) {f φ : ZMod L.val → ℝ}
    {H H' : Finset (Cube L)} {M U : ℝ} {n : ℕ},
    (∀ z, 0 ≤ f z ∧ f z ≤ 1) → 2 ≤ n → 2*n ≤ L.val →
    (∀ z, |φ (z+1) - φ z| ≤ 1) →
    (∀ x : Cube L, ∀ z, φ (z+1) ≠ φ z → level (x 0-z) ≤ 3*n+2 → x ∈ H) →
    (∀ x ∈ H, ∀ y, radius (y-x) ≤ 1 → y ∈ H') →
    (∀ x ∈ H', (frame G L).m (fun z => f (z 0)) x ≤ M) →
    (∀ x ∈ H, f (x 0) * (frame G L).m (fun z => f (z 0)) x ≤ U) →
    0 ≤ U →
    let T := (frame G L).T (fun z => f (z 0))
    form f φ T ≤ B * ((n:ℝ)^2 * volume L * U + M^2 * near n T + far n T)

theorem grad (G : Torus.Data N D) (L : Side) (f φ : ZMod L.val → ℝ) :
    form f φ ((frame G L).T (fun x => f (x 0))) =
      2 * Turn.gap (frame G L) (fun x => f (x 0)) (gradient φ) := by
  change _ = 2 * Turn.gap _ _ (Turn.grad (frame G L) (fun x => φ (x 0)))
  rw [Turn.gap_grad, ← mul_assoc]
  norm_num
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Response
end
