module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Setup

/-! The first column is the unchanged one-leg estimate. The second
retains both remote labels when the auxiliary dipole is removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple

open NonGaussian Scaling.Collision Split
open Fusion (Slope)
open Fusion.Estimate (Apart)
open Fusion.Estimate.Triple (Layout background first)
open NearLeg.Mirror (tip)
open NearLeg.Label (Location localSites fee)

structure Placed (i j M s : ℕ) (x u v y z w : Site) : Prop where
  original : Layout j M s u v y z w
  location : Location {y,z,w,v} u x (M*s) s
  inside : ∀ q ∈ localSites {y,z,w,v} u s, q ∈ box (4*2^i)

def Prepared (ρ : Slope) (ν : State) (K : ℝ) (M : ℕ) : Prop :=
  ∀ {i j k : ℕ} {x t u v y z w : Site} {m L : ℝ}
    (g : Placed i j M (2^k) x u v y z w), Frame ρ ν K i j x t L → k ≤ i →
    Fusion.B ν (2^k/4) ≤ m → NearLeg.width ν ρ.val k ≤ m →
    NearLeg.Label.Estimate ν g.location.domain
      (fee ν (2^k) x (K * mass ν j)) (NearLeg.Label.rate ν (2^k)) (9*m) 3

def Exchange (ρ : Slope) (ν : State) (K C : ℝ) : Prop :=
  ∀ {i j k M : ℕ} {x t u v y z w : Site} {m L : ℝ}
    (g : Placed i j M (2^k) x u v y z w), Frame ρ ν K i j x t L → k ≤ i → 0 < m →
    NearLeg.width ν ρ.val k ≤ m →
    rate ν i * Threshold.axial ν (2^k) ≤ m →
    2 * K^2 * Threshold.axial ν (M * 2^k) ≤ Threshold.axial ν (2^k) →
    NearLeg.Label.Estimate ν g.location.domain
      (fee ν (2^k) x (K * mass ν j)) (NearLeg.Label.rate ν (2^k)) m 3 →
    Dipole.corr ν (Mark.triple x t u v y z w) ≤ C * L * m^3

def Panel (ρ : Slope) (ν : State) (K δ D : ℝ) (i : ℕ) (P Q Y : Finset Site) : Prop :=
  δ * ((2:ℝ)^i)^3 ≤ P.card ∧ δ * ((2:ℝ)^i)^3 ≤ Q.card ∧
  δ * ((2:ℝ)^i)^3 ≤ Y.card ∧
  ∀ u ∈ P, ∀ v ∈ Q, Apart (2^i) δ u v Y ∧
    ∀ {j : ℕ} {x t : Site} {L : ℝ}, Frame ρ ν K i j x t L → ∀ y ∈ Y,
      mass ν i * U ν x t y y / 2 ≤ Mark.excess ν x t u v y +
        D * amp ν i * U ν x t u y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple
end
