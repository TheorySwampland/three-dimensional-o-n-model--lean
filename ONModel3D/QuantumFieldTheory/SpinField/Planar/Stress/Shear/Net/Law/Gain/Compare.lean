module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Span

/-! Short tuples are transported to the retained table before the
absolute values are taken. This uses the geometry and the exact
coincidence of the weights, including their Taylor normalizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain
open scoped Classical

variable {I J A : Type} [Fintype I] [Fintype J] [MeasurableSpace A]
    {P : Measure A} {μ : FieldLaw 2}
    {T : A → Table I} {U : A → Table J} {e : J ↪ I}
    {w : A → Weight I} {v : A → Weight J} {M L C D E F : ℝ} {n : ℕ}

theorem Near.layer (hnr : Near P μ T U e L n E) (he : 0 ≤ E)
    (hl : 0 ≤ L) (hc : 0 ≤ C) (hn : n ≤ 3)
    (ht : ∀ a, Root.Trim (T a).layout (U a).layout e L)
    (hw : ∀ a, Response.Root.Bounded (U a).layout L C (v a))
    (hwv : ∀ a (i : Fin n → J) b, w a n (e ∘ i) b = v a n i b) :
    Mean P μ (fun a ω => (T a).layer μ L (w a) n ω - (U a).layer μ L (v a) n ω)
      (count J n (C*L^3) E) := by
  let Q (i : Fin n → J) (a : A) := Grid.Included (U a).layout L n i
  have hu (i : Fin n → J) (b : Fin n → Axis) := masked (Q := Q i)
    (X := fun a ω => (T a).read μ n (e ∘ i) b ω - (U a).read μ n i b ω)
    (u := fun a => v a n i b)
    (by positivity : 0 ≤ C*L^3) he (fun a ha => hw a n hn i ha b) (fun ha => hnr i ha b)
  refine assemble hu (fun a ω => ?_)
  rw [Table.layer, (ht a).sum_included, Table.layer,← mul_sub,← Finset.sum_sub_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : Grid.Included (U a).layout L n i
  · simp only [Q,hi,ite_true,hwv,mul_sub,Finset.sum_sub_distrib]
  · simp [Q,hi]

def price (I J : Type) [Fintype I] [Fintype J] (M L C D E F : ℝ) :=
  (count I 2 (C*M^3) F + count J 2 (D*L^3) E) +
  (count I 3 (C*M^3) F + count J 3 (D*L^3) E)

theorem root_mean (hl : 0 ≤ L) (hlm : L ≤ M) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (he : 0 ≤ E) (hf : 0 ≤ F)
    (ht : ∀ a, Root.Trim (T a).layout (U a).layout e L)
    (hw : ∀ a, Response.Root.Bounded (T a).layout M C (w a))
    (hv : ∀ a, Response.Root.Bounded (U a).layout L D (v a))
    (hwv : ∀ n a (i : Fin n → J) b, w a n (e ∘ i) b = v a n i b)
    (hs₂ : Near P μ T U e L 2 E) (hs₃ : Near P μ T U e L 3 E)
    (hg₂ : Far P μ T M L 2 F) (hg₃ : Far P μ T M L 3 F) :
    (∫ a, ∫ ω, |(T a).rootRead μ M (w a) ω - (U a).rootRead μ L (v a) ω|
      ∂μ.toMeasure ∂P) ≤ price I J M L C D E F := by
  have h₂ := (hg₂.layer hf hlm (hl.trans hlm) hc (by decide) hw).add
    (hs₂.layer he hl hd (by decide) ht hv (hwv 2))
  have h₃ := (hg₃.layer hf hlm (hl.trans hlm) hc le_rfl hw).add
    (hs₃.layer he hl hd le_rfl ht hv (hwv 3))
  refine Mean.bound ((h₂.add h₃).congr ?_)
  intro a ω
  unfold Table.rootRead
  ring

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
