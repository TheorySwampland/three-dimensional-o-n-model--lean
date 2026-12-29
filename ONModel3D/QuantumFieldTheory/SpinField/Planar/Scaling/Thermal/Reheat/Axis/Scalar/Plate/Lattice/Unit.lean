module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Continuity.Unit

/-! Readings on the same negative lattice half-space, with finite
magnetic approximants in the reflected norm, give the unit-time
vacuum packets. No diagonal norm of a continuum tensor is postulated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate

local notation "Ω" => SpinConfiguration 2

open Set

def Captured (S : LatticeFamily) (Q : FieldLaw 2) (f : Probe → ℂ)
    (c : Probe →₀ ℝ) (D : ℝ) : Prop :=
  ∃ (b : ℕ → Length.Band) (a z : ℕ → Spacing) (X : ℕ → Ω → ℝ),
    Realization S b a z Q ∧ measured b a z X f ∧ (∀ᶠ n in atTop, negative (X n)) ∧
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
        square (b n) (X n - polynomial (a n) (z n) c) ≤ D^2+ε

variable {S : LatticeFamily} {Q : FieldLaw 2} {f : Probe → ℂ}
  {c : Probe →₀ ℝ} {D : ℝ}

theorem Captured.bound (h : Captured S Q f c D)
    (hS : IsRawField S) (B : Reflection Q) (hD : 0 ≤ D) :
    Bounded B.vector
      (fun p => f p - ⟪Finsupp.linearCombination ℂ B.vector (lift c),B.vector p⟫_ℂ) D := by
  obtain ⟨b,a,z,X,hw,hX,hneg,hsq⟩ := h
  let V := Finsupp.linearCombination ℂ B.vector (lift c)
  have hp : measured b a z (fun n => polynomial (a n) (z n) c)
      (fun p => ⟪V,B.vector p⟫_ℂ) := polynomial_limit hw hS B c
  have hn : ∀ᶠ n in atTop, negative (polynomial (a n) (z n) c) :=
    polynomial_negative z c hw.fine
  exact (hX.sub hp hneg hn).bounded hw hS B hD
    ((hneg.and hn).mono fun _ hi => hi.1.sub hi.2) hsq

theorem Captured.distance (h : Captured S Q f c D)
    (hS : IsRawField S) {B : Reflection Q} (hD : 0 ≤ D)
    {X : B.Space} (hx : X ∈ (Submodule.span ℂ (range B.vector)).topologicalClosure)
    (hf : ∀ p, ⟪X,B.vector p⟫_ℂ = f p) :
    ‖X - Finsupp.linearCombination ℂ B.vector (lift c)‖ ≤ D := by
  have hm : Finsupp.linearCombination ℂ B.vector (lift c) ∈
      (Submodule.span ℂ (range B.vector)).topologicalClosure := by
    rw [← Finsupp.range_linearCombination ℂ (v := B.vector)]
    exact (LinearMap.range _).le_topologicalClosure (LinearMap.mem_range_self _ _)
  exact (h.bound hS B hD).le hD (Submodule.sub_mem _ hx hm)
    fun p => by rw [inner_sub_left,hf]

variable {K : Set (FieldLaw 2)} {T : ∀ Q, Q ∈ K → Entries}

/-- Both controls use only two-point reflected readings of finite
lattice functions and their differences from finite magnetic words. -/
theorem packets (hS : IsRawField S) (M : ∀ Q ∈ K, Reflection Q) (hD : 0 ≤ D)
    (hu : ∀ i j, ∀ x : K, Captured S x (reading (T x x.property) i j 1) 0 D)
    (ha : ∀ i j, ∀ x : K, ∀ ε > (0:ℝ), ∃ c : Probe →₀ ℝ, ∀ᶠ y : K in 𝓝 x,
      Captured S y (reading (T y y.property) i j 1) c ε) : Packets M T D := by
  intro i j
  have hb (x : K) : Bounded (M x x.property).vector
      (reading (T x x.property) i j 1) D := by
    have hz : lift 0 = 0 := by simp [lift]
    simpa only [hz,map_zero,inner_zero_left,sub_zero] using (hu i j x).bound hS (M x x.property) hD
  choose X hx hd he using fun x => (hb x).exists hD
  refine ⟨X,?_,hd,he⟩
  intro x ε hε
  obtain ⟨c,hc⟩ := ha i j x ε hε
  exact ⟨lift c,hc.mono fun y hy =>
    hy.distance hS (B := M y y.property) hε.le (hx y) (he y)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice
end
