module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Auxiliary

/-! A scale for the three nearby marks with two distinct labelled
remote legs. Only the local charge record is required here. The
remote price L is paid once per word, also at bounded separations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple

open NonGaussian Scaling.Collision Split
open Fusion (Slope)
open Fusion.Estimate (Apart)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)

def Remote (j : ℕ) (x : Site) : Prop :=
  2 * (2:ℝ)^j ≤ ‖x‖ ∧ ‖x‖ ≤ 32 * (2:ℝ)^j

structure Record (ρ : Slope) (ν : State) (K : ℝ) (i : ℕ) : Prop where
  inner : Charge.Regular (boxSum ν) (3 - ρ.val) K (2^i)
  localCharge : Charge.Regular (Qualification.amplitude ν) (-ρ.val) K (2^i)

structure Frame (ρ : Slope) (ν : State) (K : ℝ) (i j : ℕ) (x t : Site) (L : ℝ) : Prop where
  gap : i + 8 ≤ j
  record : Record ρ ν K i
  pos : 0 < L
  remote : Remote j x
  lower : ∀ q ∈ box (4*2^i), mass ν j / K ≤ twoPoint ν (x-q)
  upper : ∀ q ∈ box (4*2^i), twoPoint ν (x-q) ≤ K * mass ν j
  one : ∀ q ∈ box (4*2^i), ∀ k : ℕ, k ≤ i → ∀ p : Site, (2:ℝ)^k ≤ dist p q →
    U ν q q x p ≤ K * mass ν j * NearLeg.width ν ρ.val k
  diagonal : ∀ q ∈ box (4*2^i), U ν x t q q ≤ K * L * rate ν i
  both : ∀ q ∈ box (4*2^i), ∀ w ∈ box (4*2^i), U ν x t q w ≤ K * L

/-- In the right column the two partners of x and t cost L, or L⋅b
when the partners coincide. -/
structure Data (ν : State) (x t u y w p : Site) (K a b d m L : ℝ) : Prop where
  lower : ∀ q ∈ [w,y], a / K ≤ twoPoint ν (x-q)
  upper : ∀ q ∈ [w,y,p], twoPoint ν (x-q) ≤ K * a
  diagonal : ∀ q ∈ [w,y], U ν x t q q ≤ K * L * b
  both : ∀ q ∈ [w,y,u], ∀ r ∈ [w,y,u], U ν x t q r ≤ K * L
  one : ∀ q ∈ [w,y], U ν q q x p ≤ K * a * m
  pair : ∀ q ∈ [w,y,u], twoPoint ν (p-q) ≤ d

def second (ν : State) (x t y w p s : Site) : ℝ :=
  Dipole.corr ν (Fusion.Estimate.Triple.background x y w p * evaluation t / evaluation s)

def Right (ν : State) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ {x t u y w p : Site} {a b d m L : ℝ},
    0 < a → 0 < b → 0 < d → 0 < m → 0 < L → Data ν x t u y w p K a b d m L →
    (∀ s ∈ [w,y], second ν x t y w p s ≤ C * (L*b*d + L*m)) ∧
    second ν x t y w p u ≤ C * L * d ∧
    second ν x t y w p p ≤ C * L

def Bound (ρ : Slope) (ν : State) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, 0 < D ∧
    ∀ {i j : ℕ} {x t u v : Site} {L : ℝ} {Y : Finset Site},
      Frame ρ ν K i j x t L → Apart (2^i) δ u v Y →
      Mark.Charges ρ ν x t u v Y (2^i)
        (D * L * (((2:ℝ)^i)^ρ.val * amp ν i)^3)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple
end
