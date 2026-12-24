module

public import ONModel3D.Definition.Phase
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Lattice spectra and the transverse spin amplitude

Fourier inversion uses lattice sites for spins and bond midpoints for
currents. The zero-field coefficient of the spin spectrum fixes the amplitude
in both the stiffness law and the ordered-phase expansion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory
open scoped InnerProductSpace Topology

/-- Wave vectors in radians per lattice spacing. -/
abbrev Momentum : Type := Fin 3 → ℝ

/-- A fundamental cube for the reciprocal lattice. -/
def zone : Set Momentum := Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi)

/-- Squared Euclidean momentum in the Newton and transverse symbols. -/
def momentumSq (k : Momentum) : ℝ := ∑ i, (k i) ^ 2

/-- Recover the lattice kernel by Fourier inversion with displacement `x + d`.
The symbol is continuous off zero in the open cube. No lattice sum at zero
momentum or absolute summability of the real-space kernel is required. -/
def HasSymbol (K : Site → ℝ) (d : Momentum) (F : Momentum → ℂ) : Prop :=
  IntegrableOn F zone ∧ ContinuousOn F (interior zone \ {0}) ∧
    ∀ x : Site, (K x : ℂ) =
      (∫ k in zone, Complex.exp (Complex.I * (∑ i, k i * ((x i : ℝ) + d i) : ℝ)) * F k) /
        (2 * (Real.pi : ℂ)) ^ 3

variable {N : ℕ+}

/-- Unit angular velocity from `e` towards `f` for an orthonormal pair. -/
def planeRotation (e f : Spin N) : SpinSpace N →L[ℝ] SpinSpace N :=
  (innerSL ℝ e.val).smulRight f.val - (innerSL ℝ f.val).smulRight e.val

/-- Current on the positive `i` bond based at `x` for an infinitesimal rotation. -/
def current (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N)
    (i : Fin 3) (x : Site) (σ : SpinConfiguration N) : ℝ :=
  β * ⟪T (σ x).val, (σ (x + Pi.single i 1)).val⟫_ℝ

/-- Mixed second derivative of the twist free energy. The contact term
contributes only when the two oriented bonds coincide. -/
def twist (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T S : SpinSpace N →L[ℝ] SpinSpace N) (i j : Fin 3) (x : Site) : ℝ :=
  let contact := β / 2 * ∫ σ,
    (⟪T (σ 0).val, S (σ (Pi.single i 1)).val⟫_ℝ +
     ⟪S (σ 0).val, T (σ (Pi.single i 1)).val⟫_ℝ) ∂ν.toMeasure
  (if i = j ∧ x = 0 then contact else 0) -
    ∫ σ, current β T i 0 σ * current β S j x σ ∂ν.toMeasure

/-- The coefficient of the spatial transverse projector at nonzero momentum
tending to zero from arbitrary directions. Each bond is placed at its midpoint. -/
def HasResponse (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T S : SpinSpace N →L[ℝ] SpinSpace N) (r : ℝ) : Prop :=
  ∀ i j : Fin 3, ∃ F : Momentum → ℂ,
    HasSymbol (twist β ν T S i j) ((Pi.single j 1 - Pi.single i 1) / 2) F ∧
    Tendsto (fun k => F k -
      (r * ((if i = j then 1 else 0) - k i * k j / momentumSq k) : ℝ))
      (𝓝[≠] 0) (𝓝 0)

/-- The centered spin spectrum has Newton coefficient `A` on the internal
space perpendicular to the magnetization and zero coefficient along it. -/
def HasSpinAmplitude (ν : ProbabilityMeasure (SpinConfiguration N))
    (e : Spin N) (A : ℝ) : Prop :=
  ∀ u v : SpinSpace N, ∃ F : Momentum → ℂ,
    HasSymbol (fun x => ∫ σ,
      ⟪u, (σ 0).val - magnetization ν⟫_ℝ * ⟪v, (σ x).val - magnetization ν⟫_ℝ
        ∂ν.toMeasure) 0 F ∧
    Tendsto (fun k => momentumSq k * F k) (𝓝[≠] 0)
      (𝓝 ((A * (⟪u, v⟫_ℝ - ⟪u, e.val⟫_ℝ * ⟪e.val, v⟫_ℝ) : ℝ) : ℂ))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
