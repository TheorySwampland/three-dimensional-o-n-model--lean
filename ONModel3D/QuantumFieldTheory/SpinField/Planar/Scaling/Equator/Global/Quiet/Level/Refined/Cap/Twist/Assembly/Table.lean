module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Radius

/-! The finite physical tables for a fixed depth and rapidity.
A common admissible dyadic time is used for both main disks and
every terminal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly

open Set Metric Filter
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Refined.Dyadic (step)
open Cap.Row (self)
open Cap.Local (response)
open Twist.Price (Actual Bounded Projected)
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {D : VonNeumannAlgebra H}
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K : Submodule ℂ H} {u κ t' r i o d C : ℝ} {k N : ℕ}

def radius (u : ℝ) (d : Bool) := if d then Fan.radius u 2 else Fan.radius u 1

def Table (M : Set ℂ → VonNeumannAlgebra H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (q : Reading D Ω J l p) (V : ℕ → ℕ → Motion H)
    (k N : ℕ) (u d C κ : ℝ) (i o R : Bool → ℝ)
    (h : ∀ b, Cyclic (M (ball 0 (R b))) Ω)
    (v : ∀ b, Cyclic (M (ball 0 (R b))).commutant Ω) : Prop :=
  ∃ t' ∈ Ioo (1:ℝ) 2, ∃ (F : ℕ → Book.Index k N → H → ℝ)
    (W : Bool → ℕ → H) (z : Bool → H),
    (∀ b : Bool, Principal M Ω K κ t' (radius u b) (i b) (o b) (h b) (v b)
      (fun n => F n (.inl b)) (W b) (z b)) ∧
    ∀ᶠ n in atTop, Panel M K q V k N u d C (F n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly
end
