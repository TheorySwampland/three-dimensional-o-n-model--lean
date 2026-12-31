module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Shoulder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Join.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Price

/-! The two oriented readings needed at a circular terminal after centering the frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Real Biarc
open Pivot.Tent (chip outer width)
open Strong.Hinge (Paid)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)
open scoped ENNReal

structure Facing (f k : Frame) (a b h L : ℝ) (e : Bool) (N U : Set ℂ) : Prop where
  lower : IsOpen N
  upper : IsOpen U
  nested : N ⊆ U
  inside : U ⊆ f.disk (2*L)
  positive : ∀ z ∈ f.disk (2*L), h/10^10 < ‖stereo z-f.base‖ →
    0 < sign e (profile f k a b (stereo z)) → z ∈ N
  negative : ∀ z ∈ f.disk (2*L), h/10^10 < ‖stereo z-f.base‖ →
    sign e (profile f k a b (stereo z)) < 0 → z ∉ U
  inner : ∀ z ∈ f.disk (2*L), ‖stereo z-f.base‖ ≤ h/10^10 →
    h^2/10^16 < sign e (f.score b (stereo z)) → z ∈ N
  outer : ∀ z ∈ f.disk (2*L), ‖stereo z-f.base‖ ≤ h/10^10 →
    sign e (f.score b (stereo z)) < -(h^2/10^16) → z ∉ U

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Toll (x : H) (M : Set ℂ → VonNeumannAlgebra H) (a b L t u v : ℝ) : Prop :=
  Paid x M (chip L/2) (4*(chip L)^4) a u ∧ Paid x M (chip L/2) (4*(chip L)^4) (-a) u ∧
  Paid x M (chip L/2) (4*(chip L)^4) b u ∧ Paid x M (chip L/2) (4*(chip L)^4) (-b) u ∧
  Paid x M t (Pivot.Tent.width L) b v ∧ Paid x M t (Pivot.Tent.width L) (-b) v

def price (h L C u v : ℝ) :=
  10^100 * (h^2 / L * log (exp 1 / L) * C + u + v)

def Tariff (G : Ground H) (ξ : ℝ → H) (T C : ℝ) : Prop :=
  ∀ {f k : Frame} {a b h L t u v : ℝ}, Pivot.Join.Data f k a b h L →
    ‖k.normal-f.normal‖ ≤ h/10^8 → t ∈ Icc (10^16*L) Pivot.Tent.arm →
    0 ≤ u → 0 ≤ v → Toll (ξ T) (planeNet G.net) a b L t u v →
    ∀ {e : Bool} {N U : Set ℂ}, Facing f k a b h L e N U →
      chargeAt (ξ T) (planeNet G.net N) (planeNet G.net U)
        (planeNet G.net (f.disk (2*L))).commutant ≤ ENNReal.ofReal (price h L C u v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
