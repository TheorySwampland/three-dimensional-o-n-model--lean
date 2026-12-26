module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Basic

/-! The two columns of the exchange in large-charge/gaussmark.md (5).
The far endpoint is retained in each column. At the auxiliary scale
the ordinary pair has cost d and a double insertion has cost m. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple

open NonGaussian
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open NearLeg.Label (Location fee rate)
open NearLeg.Mirror (tip)

def Remote (j : ℕ) (y : Site) : Prop :=
  2 * (2:ℝ)^j ≤ dist (far (2^j)) y ∧ dist (far (2^j)) y ≤ 8 * (2:ℝ)^j

structure Outer (ν : State) (j : ℕ) (K : ℝ) : Prop where
  lower : ∀ y, Remote j y → A ν (2^j) / K ≤ twoPoint ν (far (2^j) - y)
  upper : ∀ y, Remote j y → twoPoint ν (far (2^j) - y) ≤ K * A ν (2^j)
  charge : ∀ y, Remote j y → Charge.kernel ν (far (2^j) - y) ≤ K * B ν (2^j)^2
  both : ∀ y z, Remote j y → Remote j z →
    H ν (far (2^j)) y z ≤ K * A ν (2^j) * B ν (2^j)
  one : ∀ y, Remote j y → ∀ k : ℕ, k ≤ j → ∀ p : Site, (2:ℝ)^k ≤ dist p y →
    H ν y (far (2^j)) p ≤ K * A ν (2^j) * NearLeg.width ν (7/4) k

structure OuterAt (ρ : Slope) (ν : State) (j : ℕ) (K : ℝ) : Prop where
  lower : ∀ y, Remote j y → A ν (2^j) / K ≤ twoPoint ν (far (2^j) - y)
  upper : ∀ y, Remote j y → twoPoint ν (far (2^j) - y) ≤ K * A ν (2^j)
  charge : ∀ y, Remote j y → Charge.kernel ν (far (2^j) - y) ≤ K * B ν (2^j)^2
  both : ∀ y z, Remote j y → Remote j z →
    H ν (far (2^j)) y z ≤ K * A ν (2^j) * B ν (2^j)
  one : ∀ y, Remote j y → ∀ k : ℕ, k ≤ j → ∀ p : Site, (2:ℝ)^k ≤ dist p y →
    H ν y (far (2^j)) p ≤ K * A ν (2^j) * NearLeg.width ν (ρ.val) k

theorem Outer.at_base {ν : State} {j : ℕ} {K : ℝ} (h : Outer ν j K) :
    OuterAt Slope.base ν j K :=
  ⟨h.lower,h.upper,h.charge,h.both,h.one⟩

theorem OuterAt.original {ν : State} {j : ℕ} {K : ℝ} (h : OuterAt Slope.base ν j K) :
    Outer ν j K :=
  ⟨h.lower,h.upper,h.charge,h.both,h.one⟩

def word (x u v y z w : Site) :=
  ((evaluation x * evaluation z) / (evaluation y * evaluation w)) ^ 2 *
    (evaluation v / evaluation u)

def background (x y w p : Site) := evaluation x * evaluation p / (evaluation w * evaluation y)

def first (ν : State) (x u v y z w t : Site) :=
  Dipole.corr ν (word x u v y z w * evaluation t / evaluation x)

def second (ν : State) (x y w p t : Site) :=
  Dipole.corr ν (background x y w p * evaluation x / evaluation t)

/-- The single remote ordinary leg in the first column of the exchange. -/
def Left (ν : State) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {x u v y z w : Site} {k s : ℕ} {W m : ℝ},
    0 ≤ W → [u,v,y,z,w].Nodup → (∀ a ∈ [y,w], ¬ NearLeg.Label.zone s a u) →
    ∀ h : Location {y,z,w,v} u x k s,
    NearLeg.Label.Estimate ν h.domain (fee ν s x W) (rate ν s) m 3 →
    let d := Threshold.axial ν s
    (∀ t ∈ [w,y], first ν x u v y z w t ≤ C * W * d * m^2) ∧
    first ν x u v y z w u ≤ C * W * m^3 ∧
    first ν x u v y z w (tip s 0 y) ≤ C * W * d * m^3

structure RightData (ν : State) (x u y w p : Site) (K a b d m : ℝ) : Prop where
  lower : ∀ t ∈ [w,y], a / K ≤ twoPoint ν (x-t)
  upper : ∀ t ∈ [w,y,p], twoPoint ν (x-t) ≤ K * a
  charge : ∀ t ∈ [w,y], Charge.kernel ν (x-t) ≤ K * b^2
  both : ∀ t ∈ [w,y,u], ∀ q ∈ [w,y,u], H ν x t q ≤ K * a * b
  one : ∀ t ∈ [w,y], H ν t x p ≤ K * a * m
  pair : ∀ t ∈ [w,y,u], twoPoint ν (p-t) ≤ d

/-- The retained double at the far site in the second column. -/
def Right (ν : State) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ {x u y w p : Site} {a b d m : ℝ},
    0 < a → 0 < b → 0 < d → 0 < m → RightData ν x u y w p K a b d m →
    (∀ t ∈ [w,y], second ν x y w p t ≤ C * (b^2 * d + a * b * m)) ∧
    second ν x y w p u ≤ C * a * b * d ∧
    second ν x y w p p ≤ C * a * b

/-- Bounded separations need only the two partners of the far double. -/
def Short (ν : State) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (x u v y z w : Site) (D : ℝ), 0 ≤ D →
    (∀ t ∈ [w,y,u], ∀ q ∈ [w,y,u], H ν x t q ≤ D) → triple ν x u v y z w ≤ C * D

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple
end
