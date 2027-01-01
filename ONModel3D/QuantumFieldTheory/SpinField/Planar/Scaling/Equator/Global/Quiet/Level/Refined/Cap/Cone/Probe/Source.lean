module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Collar.Result

/-! Fix one physical dyadic sequence for each real energy vector.
The sequence is chosen before the modular time and the two radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe

open Filter Set
open Real (exp log)
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation expect expect_apply anti)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate conjugate_commutant)
open Thermal.Dose.Transport.Physical (Stage Heats Heated radial unitRadial disc)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open scoped Topology InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A D : VonNeumannAlgebra H} {P : Set H}
    {Ω x y z : H} {J C : Conjugation H} {l : Flow (Motion H)}
    {p : ℝ → H →L[ℂ] H} {r t K B d ε : ℝ} {N : ℕ}

variable (S : Stage M D P Ω J C l p) (q : Reading (M (disc 1)) Ω J l p)
local notation "D₁" => M (disc 1)

variable {m : H →L[ℂ] H}

include S in
theorem source (h : Heated M D P C (unitRadial J l p) m) (hd : 0 < d) (hz : J.act z = z)
    (he : unitRadial J l p z = exp (-d) • z) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ (X : ℕ → Row.self D₁) (Y : ℕ → Row.self (D₁).commutant),
      ∀ n : ℕ, Filtered.Collar.Pair (M := M) q (X n) (Y n) z
        (B*level n^d) (B*level n^(d-(N:ℝ))) := by
  obtain ⟨B,hB,hp⟩ := Filtered.collar S h q hd hz he N
  choose X Y hX using fun n => hp (level n) (level_ge n)
  exact ⟨B,hB,X,Y,hX⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe
end
