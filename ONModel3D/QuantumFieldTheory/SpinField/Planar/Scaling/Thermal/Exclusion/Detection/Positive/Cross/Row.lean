module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Probe

/-! Select the kernels once, keeping the same board for all readings
of both physical legs and the full countable test table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology
open Selection.Threshold (Fiber)
open ContinuousLinearMap (adjoint)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {χ ψ : P.Charge}
  (A : AdjointDisk P χ ψ l N) {s M : ℝ}

abbrev Requirement (P : Fiber) (l : Filter ι) (N : ι → ℕ) :=
  ∀ j : ℕ, Board l N (Axial.width j) → (P.E →L[ℝ] P.E) → Prop

def Holds (R : Requirement P l N) : Prop :=
  ∀ᶠ j in atTop, ∃ (b : Board l N (Axial.width j)) (E : P.E →L[ℝ] P.E),
    b.Resolves b.signed A.x A.D ∧ b.Resolves (b.conjugate b.signed) A.y E ∧ R j b E

def Strong {j : ℕ} (b : Board l N (Axial.width j))
    (T : ∀ i, Square.Map (size (Axial.width j) (N i))) : Prop :=
  ∀ k, Tendsto (fun i => dist ((b.B i).act (T i) (b.v k i))
    (b.signed i (b.v k i))) l (𝓝 0) ∧
    Tendsto (fun i => dist (adjoint ((b.B i).act (T i)) (b.v k i))
      (adjoint (b.signed i) (b.v k i))) l (𝓝 0)

def Selected (R : Requirement P l N) (s : ℝ) (j : ℕ)
    (K : Board.Patch N (Axial.width j)) : Prop :=
  ∃ (b : Board l N (Axial.width j)) (E : P.E →L[ℝ] P.E)
    (J : Board.Patch N (Axial.width j)) (T : ∀ i, Square.Map (size (Axial.width j) (N i)))
    (hs : 0 ≤ s),
    b.Resolves b.signed A.x A.D ∧ b.Resolves (b.conjugate b.signed) A.y E ∧
    R j b E ∧ (∀ i, K i = (J i).scaled hs) ∧ b.Fitted J T b.signed ∧ Strong b T

theorem row_strong (hn : Tendsto N l atTop) (hs : 0 ≤ s) (hm : s ≤ M)
    {j : ℕ} (b : Board l N (Axial.width j)) (hx : b.Resolves b.signed A.x A.D)
    {E : P.E →L[ℝ] P.E} (hy : b.Resolves (b.conjugate b.signed) A.y E) :
    ∃ (J : Board.Patch N (Axial.width j)) (T : ∀ i, Square.Map (size (Axial.width j) (N i))),
      A.Row s M j (fun i => (J i).scaled hs) ∧ b.Fitted J T b.signed ∧ Strong b T := by
  obtain ⟨J,T,hT,hv⟩ := b.clamp.realize (size_large (Axial.width_pos j) hn) b.cyclic
  have hJ : b.Fitted J T b.signed := ⟨hT,(hv 0).1,(hv 0).2⟩
  have h₁ := (hJ.records hn (Axial.width_pos j) hx).scaled hs hm
  have h₂ := (hJ.dual.records hn (Axial.width_pos j) hy).scaled hs hm
  refine ⟨J,T,⟨h₁,h₂,⟨b,E,J,T,hs,hx,hy,fun _ => rfl,hJ,hv⟩,fun m h₃ => ?_⟩,hJ,hv⟩
  change Tendsto _ l (𝓝 (‖A.D (s • A.x.state (m+j))‖^2))
  rw [map_smul,norm_smul,Real.norm_of_nonneg hs,mul_pow]
  exact ((hJ.axial hn hx m h₃).const_mul _).congr fun i => (reflected_scaled (J i) hs _).symm

theorem row (hn : Tendsto N l atTop) (hs : 0 ≤ s) (hm : s ≤ M)
    {j : ℕ} (b : Board l N (Axial.width j)) (hx : b.Resolves b.signed A.x A.D)
    {E : P.E →L[ℝ] P.E} (hy : b.Resolves (b.conjugate b.signed) A.y E) :
    ∃ (J : Board.Patch N (Axial.width j)) (T : ∀ i, Square.Map (size (Axial.width j) (N i))),
      A.Row s M j (fun i => (J i).scaled hs) ∧ b.Fitted J T b.signed := by
  obtain ⟨J,T,hJ,hT,_⟩ := row_strong A hn hs hm b hx hy
  exact ⟨J,T,hJ,hT⟩

variable {R : Requirement P l N}

theorem rows (hn : Tendsto N l atTop) (hs : 0 ≤ s) (hm : s ≤ M) (hr : Holds A R) :
    ∃ K : Family N Axial.width, ∀ᶠ j in atTop,
      A.Row s M j (K j) ∧ Selected A R s j (K j) := by
  let : ∀ j : ℕ, Nonempty (Board.Patch N (Axial.width j)) :=
    fun _ => ⟨fun _ => ⟨fun _ => 0,continuous_const,fun _ => le_rfl⟩⟩
  refine ⟨fun j => Classical.epsilon (fun J => A.Row s M j J ∧ Selected A R s j J),?_⟩
  filter_upwards [hr] with j hj
  obtain ⟨b,E,hx,hy,hR⟩ := hj
  obtain ⟨J,T,hJ,hT,hv⟩ := row_strong A hn hs hm b hx hy
  have h : ∃ J, A.Row s M j J ∧ Selected A R s j J :=
    ⟨_,hJ,b,E,J,T,hs,hx,hy,hR,fun _ => rfl,hT,hv⟩
  exact Classical.epsilon_spec h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
