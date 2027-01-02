module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Series.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bridge.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! No relation between the two finite label types is required.
The comparison is made on the canonical common refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Series

open Real
open Cap.Pass (coefficient)
open Twist.Log (loss)
open Refined.Dyadic (step)

variable {a A b q l s t δ : ℝ} {m n : ℕ}

open Set Filter Metric
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Cap.Reservoir (Charts)
open Twist.Subchart (Frame Reads)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B P Q R : VonNeumannAlgebra H} {Ω x y z : H} {K : Submodule ℂ H} {U : Motion H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {M : Set ℂ → VonNeumannAlgebra H}
    {κ A₀ : ℝ} {N : ℕ} {E T : Set ℂ} {w : ℕ → H}

def Sample (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (M : Set ℂ → VonNeumannAlgebra H)
    (κ a : ℝ) (E T : Set ℂ) (P Q R : VonNeumannAlgebra H) (x : H) :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (D : ι → Set ℂ),
    Frame M Ω κ a D E T B ∧ Subchart.Reads u v M κ a E T D P Q R x

structure Plan (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (B : VonNeumannAlgebra H)
    (κ t : ℝ) (E T : Set ℂ) (m N : ℕ) (l A A₀ δ : ℝ) : Prop where
  time : 0 < t
  nonempty : T.Nonempty
  length : 0 ≤ δ
  amount : 0 ≤ A
  radius : 0 < l
  room : ∀ p ∈ closure T, M (ball p l) ≤ B
  fit : 100 * step t m ≤ l
  price : ∀ n ≥ m, Lever.Local M Ω N (step t (n+1)) A₀ A
  cover : ∀ n ≥ m, Terminal.ShortAt (frontier E) (step t (n+1)) δ
  small : ∀ n ≥ m, ∀ X Y Z, Section.Cut (Cell.envelope κ) E (2*step t (n+1)) (step t (n+1))
    X Y Z → Dyadic.Small N (step t (n+1)) A₀ X Y Z

variable [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]

theorem Plan.adjacent (d : Plan M Ω B κ t E T m N l A A₀ δ)
    (g : Mesh.Input M Ω) (f : Charts M Ω U K q)
    (hb : conjugate U B = B) (hk : Nest.Reduces u v K)
    (hn : m ≤ n) (hx : Sample u v M κ (step t n) E T P Q R x)
    (hy : Sample u v M κ (step t (n+1)) E T P Q R y) :
    dist (K.starProjection x) (K.starProjection y) ≤
      Lever.factor δ (step t (n+1)) * Lever.rate A q l (step t (n+1)) := by
  have he : step t n = 2*step t (n+1) := by rw [Dyadic.half]; ring
  rw [he] at hx
  obtain ⟨_,_,_,_,d₁,h₁⟩ := hx
  obtain ⟨_,_,_,_,d₂,h₂⟩ := hy
  obtain ⟨W,hW,hw⟩ := d.cover n hn
  have hh := Terminal.Bridge.decreasing d.time (hn.trans (Nat.le_succ n))
  rw [dist_eq_norm]
  exact Lever.adjacent g d₁ d₂ hW hw f hb hk d.radius d.room d.nonempty d.amount
    (by linarith only [hh,d.fit]) (d.price n hn) (d.small n hn) h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Series
end
