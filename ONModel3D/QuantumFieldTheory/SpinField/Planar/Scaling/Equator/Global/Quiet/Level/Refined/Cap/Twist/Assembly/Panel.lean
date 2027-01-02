module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Principal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Depth

/-! A single common exterior cancellation and the two physical
prices. Terminal entries are controlled on the entire magnetic
sector, while each node pays only on the specified energy. -/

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

structure Panel (M : Set ℂ → VonNeumannAlgebra H) (K : Submodule ℂ H)
    (q : Reading D Ω J l p) (V : ℕ → ℕ → Motion H)
    (k N : ℕ) (u d C : ℝ) (F : Book.Index k N → H → ℝ) : Prop where
  cancel : ∀ Y : self (Mesh.outside M u).commutant,
    ∑ i, Book.sign i * response (F i) Ω (Y.val Ω) = 0
  leaves : ∀ j : Fin (count k N),
    Projected q.disk.1 q.disk.2 K (V N j.val) (F (.inr (.inl j))) C
  nodes : ∀ n : Fin (N+1), ∀ j : Fin (count k n.val),
    Twist.Price.Bounded q (V n.val j.val) (F (.inr (.inr ⟨n,j⟩))) d
      (C * (Fan.relative N n.val)^((1:ℝ)/32))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly
end
