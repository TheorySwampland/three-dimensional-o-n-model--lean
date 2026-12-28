module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Finite

/-!
# A radial bound for the difference of two physical widths
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

open ContactGrid (spinWord spinWord_bounded)
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

namespace Outside

variable {m : ℕ} {n : ℕ → ℕ} {c : Part} {Z : Gap.Local c n}
    {G : ScalarStressKernel 2 (Fin 2)} {p : ℝ} {y : Config 2 (m+1)}

open Plane (Atom form packet bracket)
open Insertion.Radial (Index profile)

def value (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (l : Fin m → Fin 2)
    (y : Config 2 (m+1)) (a : Atom) : ℝ :=
  Gap.target G c (Fin.cons (a.label 0) (Fin.cons (a.label 1) l))
    (Fin.cons (y 0 + a.point 0) (Fin.cons (y 0 + a.point 1) (Fin.tail y)))

/-- The response to a finite family of pairs is bounded by its radial Gram form. -/
def Control (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (l : Fin m → Fin 2)
    (y : Config 2 (m+1)) (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ {ι : Type} [Fintype ι] (a : ι → Atom),
    (∑ i, (a i).coeff * value G c l y (a i)) ^ 2 ≤ form (magneticExtension K) Δ a a * D

def negate (a : Atom) : Atom := { a with coeff := -a.coeff }

variable {ι : Type} [Fintype ι]

def difference (a b : ι → Atom) : ι ⊕ ι → Atom :=
  Sum.elim a (negate ∘ b)

theorem difference_form (hc : G.IsConformal (fun _ => Δ)) (a b : ι → Atom) :
    form G Δ (difference a b) (difference a b) =
      form G Δ a a - 2 * form G Δ a b + form G Δ b b := by
  have h₁ (u v : Atom) : bracket G Δ (negate u) v = -bracket G Δ u v := by
    rw [bracket, bracket]
    change -u.coeff * v.coeff * _ = _
    rw [neg_mul, neg_mul]
    rfl
  have h₂ (u v : Atom) : bracket G Δ u (negate v) = -bracket G Δ u v := by
    rw [Plane.bracket_comm hc, h₁, Plane.bracket_comm hc]
  simp only [form, difference, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, h₁, h₂, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  change form G Δ a a + -form G Δ b a + -(form G Δ a b + -form G Δ b b) = _
  rw [Plane.form_comm hc b a]
  unfold form
  ring

theorem difference_value (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (l : Fin m → Fin 2)
    (y : Config 2 (m+1)) (a b : ι → Atom) :
    ∑ i, (difference a b i).coeff * value G c l y (difference a b i) =
      (∑ i, (a i).coeff * value G c l y (a i)) -
      ∑ i, (b i).coeff * value G c l y (b i) := by
  have he (v : Atom) : (negate v).coeff * value G c l y (negate v) =
      -(v.coeff * value G c l y v) := by rw [← neg_mul]; rfl
  simp only [difference, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, he, Finset.sum_neg_distrib, sub_eq_add_neg]

def response (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ)
    (A : Tensor) (l : Fin m → Fin 2) (y : Config 2 (m+1)) (t : ℝ) : ℝ :=
  Gap.Compact.split G c Δ B 1 ![A] ![y 0] ![t] m l (Fin.tail y)

theorem packet_value (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ)
    (A : Tensor) (l : Fin m → Fin 2) (y : Config 2 (m+1))
    {t : ℝ} (ht : 0 < Real.sqrt 2 * t) (hu : Real.sqrt 2 * t ≤ 1 / 2) :
    ∑ i, (packet Δ B A ht hu i).coeff * value G c l y (packet Δ B A ht hu i) =
      response G c Δ B A l y t := by
  rw [response, Gap.Compact.split_one]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [packet, value, Visitor.labels, Visitor.points, sub_eq_add_neg]
  rfl

end Outside


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
