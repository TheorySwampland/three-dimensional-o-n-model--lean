module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Film.Core

/-! The zero-shift drift on a branch cancels the angle at its starting
point, leaving only the terminal angle and the independent increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film

open Finset MeasureTheory PhaseDiagram Four.Stream
open LayerBridge.Capacity (exchange)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ : ℝ}

theorem align_tilt (s : ℝ) (A C Z : ℂ) :
    Real.exp (C * conj A).re * Polar.tilt s (A * conj C) Z =
      Real.exp (-(s * ‖A * conj C‖^2 / 2)) * Real.exp ((C * Z) * conj A).re := by
  rw [Polar.tilt, ← Real.exp_add, ← Real.exp_add]
  rw [map_mul, starRingEnd_self_apply, mul_comm (conj A), sub_mul, one_mul,
    ← mul_assoc, mul_comm Z, Complex.sub_re]
  congr 1
  ring

variable (G : Graph N V E)

def segment (r : History N V E m) (θ : Frame V E m → Circle) (i : Branch E) :=
  center (G.film r θ).1 i * Polar.last ((G.film r θ).2 i)

def increment (Δ : ℝ) (r : History N V E m) (θ : Frame V E m → Circle) (i : Branch E) :=
  Polar.weight Δ (r.2 i) (fun j => θ (i.2,.inr (i.1,j)))

def angular (Δ : ℝ) (r : History N V E m) (θ : Frame V E m → Circle) (i : Branch E) :=
  Real.exp (segment G r θ i * conj (source G (G.film r θ).1 i)).re *
    increment Δ r θ i

theorem drift_sq (r : History N V E m) (θ : Frame V E m → Circle) (i : Branch E) :
    ‖G.drift (G.film r θ).1 i‖^2 = amplitude G r i ^ 2 := by
  rw [Graph.drift, norm_mul, Complex.norm_conj, norm_A_film, norm_center_film, mul_pow, sq_abs,
    amplitude, mul_pow]

theorem align_density (hΔ : 0 < Δ) (r : History N V E m) (θ : Frame V E m → Circle)
    (i : Branch E) :
    align G (G.film r θ).1 i * Polar.density Δ (G.drift (G.film r θ).1 i) ((G.film r θ).2 i) =
      piece G Δ r i * angular G Δ r θ i := by
  have hd : Polar.density Δ (G.drift (G.film r θ).1 i) ((G.film r θ).2 i) =
      Polar.base Δ (r.2 i) * increment Δ r θ i *
        Polar.tilt (m * Δ) (G.drift (G.film r θ).1 i) (Polar.last ((G.film r θ).2 i)) :=
    Polar.density_points hΔ (G.drift (G.film r θ).1 i) (r.2 i) (fun j => θ (i.2,.inr (i.1,j)))
  have he : align G (G.film r θ).1 i *
      Polar.tilt (m * Δ) (G.drift (G.film r θ).1 i) (Polar.last ((G.film r θ).2 i)) =
      Real.exp (-(m*Δ*‖G.drift (G.film r θ).1 i‖^2/2)) *
        Real.exp (segment G r θ i * conj (source G (G.film r θ).1 i)).re :=
    align_tilt _ (source G (G.film r θ).1 i) (center (G.film r θ).1 i) (Polar.last ((G.film r θ).2 i))
  rw [drift_sq] at he
  rw [hd, mul_left_comm, he, piece, angular]
  ring

variable [Fintype V] [Fintype E]

theorem density (hΔ : 0 < Δ) (r : History N V E m) (θ : Frame V E m → Circle) :
    G.pathDensity Δ (G.film r θ) = radial G Δ r * ∏ i, angular G Δ r θ i := by
  rw [Graph.pathDensity, core_eq, mul_assoc, ← prod_mul_distrib]
  simp_rw [align_density G hΔ]
  rw [prod_mul_distrib, radial, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film
end
