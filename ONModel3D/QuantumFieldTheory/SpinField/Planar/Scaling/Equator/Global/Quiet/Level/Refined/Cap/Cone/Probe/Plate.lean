module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Image

/-! Interpolation of a fixed sequence of paired operators. The
quarter vectors at radii r and r² are linked by the same heat step
as the transported unit-radius vector. -/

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

variable (q : Reading A Ω J l p)

local notation "D₀" => radial J l p

theorem plate (h : Heats J l p) (hΩ : ‖Ω‖ = 1)
    (hr : r ∈ Ioc (0:ℝ) 1) (hB : 0 ≤ B) (hd : 0 ≤ d) (hN : 2*d+2 ≤ N)
    {X X' X'' : ℕ → Row.self A} {Y Y' Y'' : ℕ → Row.self A.commutant}
    (hb : ∀ n, ‖X n‖ ≤ B*level n^d)
    (he : ∀ n, ‖(Row.quarter q.disk.1 q.disk.2) (X n)-z‖ ≤ B*level n^(d-(N:ℝ)))
    (hp : ∀ n, Placed q r t (X n) (Y n) (X' n) (Y' n))
    (hp' : ∀ n, Placed q (r*r) t (X n) (Y n) (X'' n) (Y'' n)) :
    (unitary (standard q.disk.1 q.disk.2)) (-t) z ∈ range (D₀ r) ∧ ‖inverse J l p r ((unitary (standard q.disk.1 q.disk.2)) (-t) z)‖ ≤ B*2^d + fee B d ∧
      ∀ n, ‖(Row.opposite q.disk.1 q.disk.2) (Y' n)-inverse J l p r ((unitary (standard q.disk.1 q.disk.2)) (-t) z)‖ ≤ fee B d * (1/2:ℝ)^n := by
  let f (n : ℕ) := (Row.opposite q.disk.1 q.disk.2) (Y'' n)
  have hf (n : ℕ) : ‖f n‖ ≤ B*level n^d := by
    rw [show f n = (Row.quarter q.disk.1 q.disk.2) (X'' n) from (hp' n).equal]
    exact (Row.quarter_le _ _ hΩ (X'' n)).trans ((hp' n).boundX.trans (hb n))
  have hd' (n : ℕ) : ‖D₀ (r*r) (f n) - (unitary (standard q.disk.1 q.disk.2)) (-t) z‖ ≤ B * level n^(d-(N:ℝ)) := by
    obtain ⟨h₁,h₂⟩ := step q h hr (hp n) (hp' n)
    unfold f
    rw [← h.radial_mul hr hr,h₁,h₂,← map_sub,LinearIsometryEquiv.norm_map]
    exact he n
  obtain ⟨h₁,h₂,h₃⟩ := Cone.lift h hr hB hd hN hf hd'
  refine ⟨h₁,h₂,fun n => ?_⟩
  rw [← (step q h hr (hp n) (hp' n)).1]
  exact h₃ n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe
end
