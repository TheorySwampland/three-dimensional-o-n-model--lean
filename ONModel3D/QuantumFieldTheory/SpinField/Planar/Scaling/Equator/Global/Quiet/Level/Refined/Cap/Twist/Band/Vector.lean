module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Band.Head
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Real
import Mathlib.Tactic.Positivity

/-! An actual vector for the empty-core head with its uniform
cost. No bound for the fine edge is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Band

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}
    {P Q R B : VonNeumannAlgebra H} {I E O T V : Set ℂ}
    {c : ℂ} {s r i o : ℝ}
open Belt (gaps Paid)
open Cap.Window (head)
open UniqueCFT.Modular (Cyclic)
variable {Y : H →L[ℂ] H} {C : ℝ} [TopologicalSpace.SeparableSpace H]

def cost (C : ℝ) := 162*(C+12)*Projection.budget 30

omit [TopologicalSpace.SeparableSpace H] in
theorem cost_nonneg (h : 0 ≤ C) : 0 ≤ cost C :=
  mul_nonneg (by positivity) (Projection.budget_nonneg _)

theorem Budget.vector (m : Mesh.Input M Ω) (k : Budget (M O) Ω (M O).commutant (M E) C)
    (g : Gap E O) (he : E.Nonempty) (hc : 0 ≤ C) (hl : M O ≤ B)
    (h : Cyclic B Ω) (v : Cyclic B.commutant Ω) :
    ∃ y : H, ‖y‖ ≤ cost C ∧ Price.Actual h v (fun x => head (M ∅) (M E) (M O) M x Ω) y := by
  obtain ⟨g₀,_⟩ := empty m g he hc k
  obtain ⟨l,hp⟩ := g₀.ladder m g
  have w := UniqueCFT.Entropy.PulseWord.Algebra.vacuum m.unit
  have ha := Head.affine w l hp hl (show M ∅ ≤ M ∅ from le_rfl)
    (m.net.planar.locality (by simp)) l.core
  have hb := k.polynomial w l (m.net.planar.locality (by simp)) hp hl
  obtain ⟨z,hz,hr,_⟩ := Row.vector h v ha m.unit hb (by positivity)
  have hh : Price.Reads h v (fun x => head (M ∅) (M E) (M O) M x Ω) z :=
    fun Y => hr _ Y.property.1 Y.property.2
  obtain ⟨y,hy,ht⟩ := hh.actual
  exact ⟨y,hy.trans hz,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Band
end
