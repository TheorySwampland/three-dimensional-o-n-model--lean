module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Sum

/-! Transport finite field expansions only where the two actual laws agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Finset Filter Reference
open Meet (PositiveScale)
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts zero_decays)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Residual (Rep)
open Actual.Reverse (Cost)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : I → Letters A} {hh : ∀ i, Homogeneous (q i)} {S : I → ℕ}
    {l : Filter I} {y : I → ℝ}
    {V W : ∀ i, Hilbert (q i)} {G H : ∀ i, Reverse.Row A (S i)}
    {k n d : ℕ}

open Perturb.Pick (Price Accurate)
open Actual.Residual (absorb_nat)

open Actual.Polynomial (Converges)
open Actual.Update.Power (Form)
open Perturb.Pick (evaluate)
open Actual.Update (Layers)

variable {p z : Letters A} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P W₀ : ℕ → X → Hilbert p} {U : ℕ → Layers A} {x ξ : X}

def move (z : Letters A) (P : ℕ → X → Hilbert p) : ℕ → X → Hilbert z :=
  if h : p = z then h ▸ P else 0

omit [Fintype A] [MeasurableSingletonClass A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem move_same (P : ℕ → X → Hilbert p) : move p P = P := by
  simp [move]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem move_form (he : p = z) (h : Form (n+1) (P n)) : Form (n+1) (move z P n) := by
  subst z
  rwa [move_same]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem move_sum (he : p = z) (h : ∀ j < n, Converges p (U j) (P j x)) (t : ℝ) :
    summed z (∑ j : Fin n, (t^8)^(j.val+1) • U j.val) = evaluate (move z P) x n t := by
  subst z
  rw [move_same]
  exact Converges.sum (fun i : Fin n => h i.val i.isLt) _

theorem move_rep {hp : Homogeneous p} {hz : Homogeneous z} {a b c D : ℝ}
    (he : p = z) (h : Rep hp k a D b c (direction P ξ n x - W₀ n x)) :
    Rep hz k a D b c (direction (move z P) ξ n x - move z W₀ n x) := by
  subst z
  rwa [move_same,move_same]

variable {J : Type} {l' : Filter J} {ρ : J → I} {r : J → Letters A}
    {hr : ∀ j, Homogeneous (r j)} {H T : ∀ i, ℕ → X → Hilbert (q i)} {u : I → X}

theorem Error.move (h : Error l y hh k (fun i => direction (H i) ξ n (u i) - T i n (u i)))
    (hρ : Tendsto ρ l' l) (he : ∀ᶠ j in l', q (ρ j) = r j) :
    Error l' (fun j => y (ρ j)) hr k (fun j =>
      direction (move (r j) (H (ρ j))) ξ n (u (ρ j)) - move (r j) (T (ρ j)) n (u (ρ j))) := by
  intro M hM
  obtain ⟨e,he',b,hb,v,C,hC,ht⟩ := h M hM
  refine ⟨e,he',b,hb,v,C,hC,?_⟩
  filter_upwards [hρ.eventually ht,he] with j ht he
  exact move_rep he ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
