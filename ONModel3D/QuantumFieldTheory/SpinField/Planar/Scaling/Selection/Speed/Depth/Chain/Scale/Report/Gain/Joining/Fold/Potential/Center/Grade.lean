module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Tensor

/-! Evaluation convolves the row degree with the field degree, so the moving centering preserves the original grade. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

set_option maxHeartbeats 900000

namespace Center

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (h : Column l R β hc hκ hq hh D hN hs ξ Y F V T)


open Actual.Jet (Graded assemble basis scalar_multiple)
open Meet.Weight (Coeff)

theorem evaluate {E : Type} [AddCommGroup E] [Module ℝ E]
    {f : X → E →ₗ[ℝ] ℝ} {v : X → E}
    {i j : ℕ} (he : i+j = n) (p : Sampling X i) (t : Sampling X j)
    (hf : Graded i f) (hv : Graded j v) : Graded n (fun x => f x (v x)) := by
  have hu (x : X) : f x (v x) = ∑ a, basis p a x • f (p.point a) (v x) := by
    rw [← hf p x,assemble,LinearMap.sum_apply]
    exact sum_congr rfl fun a _ => LinearMap.smul_apply _ _ _
  simp_rw [hu]
  refine Graded.sum (f := fun a x => basis p a x • f (p.point a) (v x)) fun a _ => ?_
  obtain ⟨c,hc⟩ := (hv.map (f (p.point a))).scalar t
  let d : Coeff X ℝ i := p.restore (Pi.single a 1)
  have hw (x : X) : basis p a x • f (p.point a) (v x) =
      Meet.Coefficient.tensor he c d (fun _ => x) • (1:ℝ) := by
    simp only [Meet.Coefficient.tensor_apply,hc,smul_eq_mul,mul_one,d,basis]
  simp_rw [hw]
  exact scalar_multiple _ _

variable [FiniteDimensional ℝ X]

include b h in
theorem scalar_grade (s n i : ℕ) : Graded n (fun x => scalar hκ hq F V s x n i) := by
  let hp := positive (hq s i) hκ
  let a := fun x => (Hilbert.sample (q s i) hp).law (V s x n i)
  let f := fun (j : ℕ) (x : X) => F s x j i (observe hp (S s) (V s x (n-(j+1)) i))
  have ha : Graded n a :=
    (h.graded s n i).1.map (Hilbert.sample (q s i) hp).law.toLinearMap
  have hf : Graded n (fun x => ∑ j ∈ range n, f j x) := by
    refine Graded.sum (f := f) fun j hj => ?_
    have hj' := mem_range.mp hj
    obtain ⟨t⟩ := Word.Arm.sampling X (n-(j+1))
    exact evaluate (by omega) (u j) t ((b.built s).backward j i)
      ((h.graded s _ i).1.map (observe hp (S s)))
  let add : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  exact (ha.pair hf).map add

include b h in
theorem corrected_grade (s n i : ℕ) :
    Graded n (fun x => corrected hκ hq F V s x n i) := by
  let E := Hilbert (q s i)
  let L : E × ℝ →ₗ[ℝ] E := LinearMap.fst ℝ E ℝ -
    (LinearMap.snd ℝ E ℝ).smulRight (Hilbert.tests (q s i)).one
  exact ((h.graded s n i).1.pair (scalar_grade b h s n i)).map L

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
