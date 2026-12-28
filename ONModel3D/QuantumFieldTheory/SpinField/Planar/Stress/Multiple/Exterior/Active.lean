module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Split.Apart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Split.Permute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Probe

/-!
# Moving a distinguished slot through the magnetic expansion

Each interchange acts on the first four magnetic arguments.
The fixed margin on the remaining centers is preserved.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior

open Filter Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial Fixed.Construction
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a r : ℝ}
    {ι X E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ι → ℝ} {C : ℝ} {d : ℕ} {F : (ι → ℝ) → X → E}

open Stress.Geometry Insertion Insertion.Radial

open Fixed.Shell.Visitor (labels)

variable {B δ t : ℝ} {k m n : ℕ} {o : Point 2} {x : Config 2 k}
    {y : Config 2 m} {D : Tensor} {w : Fin k → ℝ} {f : ℝ → ℝ}

def active (K : Kernel 2) (Δ B : ℝ) (D : Tensor) (o : Point 2)
    (A : Fin k → Tensor) (x : Config 2 k) (w : Fin k → ℝ)
    (l : Fin m → Fin 2) (y : Config 2 m) (t : ℝ) : ℝ :=
  ∑ i : Index, coefficient Δ B t D i *
    split K Δ B k A x w (m+2) (labels l i) (pair t (o,y) i)

theorem active_zero (K : Kernel 2) (Δ B : ℝ) (D : Tensor) (o : Point 2)
    (A : Fin 0 → Tensor) (x : Config 2 0) (w : Fin 0 → ℝ)
    (l : Fin m → Fin 2) (y : Config 2 m) (t : ℝ) :
    active K Δ B D o A x w l y t =
      splitStress (magneticExtension K) Δ B t D o (.inl ∘ l) y := by
  have h := Fixed.Shell.Visitor.split_eq K Δ B (t / Real.sqrt 2) D l (o,y)
  have he : Real.sqrt 2 * (t / Real.sqrt 2) = t := by field_simp
  simpa only [active,split,Fixed.Shell.Visitor.points,pair,he] using h.symm

theorem active_step (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    {x : Config 2 (k+1)} {w : Fin (k+1) → ℝ} (hs : SpacingData a δ x y)
    (ho : Apart a o x y) (hw : ∀ i, w i ∈ Set.Icc δ (2*a))
    (B : ℝ) (D : Tensor) (A : Fin (k+1) → Tensor) (l : Fin m → Fin 2)
    (ht : 0 < t) (ht' : t ≤ 2*a) :
    active K Δ B D o A x w l y t =
      ∑ v : Index, coefficient Δ B (w 0) (A 0) v *
        active K Δ B D o (Fin.tail A) (Fin.tail x) (Fin.tail w)
          (labels l v) (pair (w 0) (x 0,y) v) t := by
  simp only [active,split,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  have h₀ := hs.positive.trans_le (hw 0).1
  have h₁ := hs.step (hw 0).1 (hw 0).2 v
  have h₂ := (ho.step h₀ (hw 0).2 v).insert h₁ ht ht' u
  have he := h₂.clear (w := Fin.tail w)
    (fun i => ⟨hs.positive.trans_le (hw i.succ).1,(hw i.succ).2⟩)
  rw [split_exchange hc B (Fin.tail A) _ _ l y u v he, mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior
end
