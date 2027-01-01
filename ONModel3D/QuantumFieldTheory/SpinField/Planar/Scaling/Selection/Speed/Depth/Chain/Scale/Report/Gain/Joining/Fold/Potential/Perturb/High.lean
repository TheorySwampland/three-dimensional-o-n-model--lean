module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Parameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Equation

/-! Factor a single high power out of the full sampled perturbation error, including the quadratic part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Finset Reference
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Pair Form extract extract_sum recover update update_form)
open Actual.Jet (curve)
open scoped Classical

open Filter MeasureTheory NonGaussian
open Actual.Jet (Tame Panel)
open Actual.Update.Ring (Step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Polynomial (multiply nonlinear)

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {l : Filter ℕ} {R S : ℕ → ℕ}
    {p q : ℕ → ℕ → Letters A} {U V : ℕ → Panel A X S}
    {m N : ℕ} {K : Channel (width m) A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {η : ℝ} {hc : Meet.Mixing.Interior K}

variable (hc : Meet.Mixing.Interior K)
    (hp : ∀ s i L x, 0 < entries (p s i) L x) (hq : ∀ s i L x, 0 < entries (q s i) L x)

def high (U V : ℕ → Panel A X S) (D N J : ℕ) : Panel A (X × ℝ) S :=
  fun s x i =>
    let u := fun n => U n s x.1 i
    let v := fun n => V n s x.1 i
    let t := x.2^8
    let a := x.2^J
    let P := nonlinear hc (hp s i) (hq s i) (S s)
    let Q := marked hc (hp s i) (hq s i) (S s)
    x.2^(8*(N+1)-(N+1)) • (Polynomial.tail u P D N t + a • tail u v Q D N t) +
      x.2^(J*2-(N+1)) • square hc (hp s i) (hq s i) (S s) D (curve u N t) (curve v N t) a

theorem high_tame (hr : Update.Ring.Physical ν η) (he : Screen ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (p s i) (q s i) η)
    (hu : ∀ n < N, Tame l R p q (U n)) (hv : ∀ n < N, Tame l R p q (V n)) (D J : ℕ) :
    Tame l R q p (high hc hp hq U V D N J) := by
  have h₁ := parameter (Polynomial.tail_tame hr ht hp hq hu D) 8
  have h₂ := parameter (tail_tame hr he ht hp hq hu hv D) 8
  have h₃ := simultaneous (square_tame hr ht hp hq
    (parameter (curve_tame hu) 8) (parameter (curve_tame hv) 8) D) J
  exact (coefficient (h₁.add (coefficient h₂ J)) (8*(N+1)-(N+1))).add
    (coefficient h₃ (J*2-(N+1)))

omit [Nonempty A] [NormedAddCommGroup X] in
theorem high_eq (U V : ℕ → Panel A X S) (s : ℕ) (x : X) (i D N J : ℕ)
    (hJ : N+1 ≤ J*2) (y : ℝ) :
    let u := fun n => U n s x i
    let v := fun n => V n s x i
    let P := nonlinear hc (hp s i) (hq s i) (S s)
    let Q := marked hc (hp s i) (hq s i) (S s)
    y^(N+1) • high hc hp hq U V D N J s (x,y) i =
      (y^8)^(N+1) • (Polynomial.tail u P D N (y^8) + y^J • tail u v Q D N (y^8)) +
        (y^J)^2 • square hc (hp s i) (hq s i) (S s) D (curve u N (y^8)) (curve v N (y^8)) (y^J) := by
  intro u v P Q
  dsimp only [high]
  rw [smul_add,smul_smul,smul_smul,← pow_add,← pow_add,
    Nat.add_sub_of_le (by omega : N+1 ≤ 8*(N+1)),Nat.add_sub_of_le hJ,pow_mul,pow_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
