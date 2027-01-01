module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Predict

/-! Scalar errors that decay exponentially in the horizon and uniformly across all interior transitions. -/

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


theorem join {c e B C : ℝ} {N : ℕ} (hB : 0 < B) (hC : 0 < C) :
    B * exp (-(c*N)) + C * exp (-(e*N)) ≤ (B+C) * exp (-(min c e*N)) := by
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))) hB.le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))) hC.le)

def Small (l : Filter ℕ) (R : ℕ → ℕ) (K : Channel (width m) A) (q : ℕ → ℕ → Letters A)
    (U : ∀ s, X → ∀ i, K.push (q s i) = q s (i+1) → ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, R s ≤ 2*i →
    ∀ ht, |U s x i ht| ≤ C * exp (-(c*R s))

namespace Small

omit [NormedSpace ℝ X] [Nonempty A] in
theorem add {U V : ∀ s, X → ∀ i, K.push (q s i) = q s (i+1) → ℝ}
    (hu : Small l R K q U) (hv : Small l R K q V) :
    Small l R K q (fun s x i ht => U s x i ht + V s x i ht) := by
  obtain ⟨c,hc,C,hC,hu⟩ := hu
  obtain ⟨e,he,B,hB,hv⟩ := hv
  refine ⟨min c e,lt_min hc he,C+B,add_pos hC hB,?_⟩
  filter_upwards [hu,hv] with s hu hv x hx i hi hr ht
  exact (abs_add_le _ _).trans ((add_le_add (hu x hx i hi hr ht) (hv x hx i hi hr ht)).trans
    (join hC hB))

omit [NormedSpace ℝ X] [Nonempty A] in
theorem sum {I : Type} {J : Finset I} {U : I → ∀ s, X → ∀ i, K.push (q s i) = q s (i+1) → ℝ}
    (h : ∀ j ∈ J, Small l R K q (U j)) :
    Small l R K q (fun s x i ht => ∑ j ∈ J, U j s x i ht) := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨1,one_pos,1,one_pos,Eventually.of_forall fun _ _ _ _ _ _ _ => ?_⟩
    simp only [sum_empty,abs_zero]
    positivity
  | insert j J hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih (fun a ha => h a (mem_insert_of_mem ha)))

end Small

theorem absorb_discount {c : ℝ} (hc : 0 < c) (i R : ℕ) (hi : i < 2*R) :
    discount (c/2) (((i+1:ℕ):ℤ)-R) * exp (-(c*R)) ≤ exp (-(c/2*R)) := by
  rw [discount,← Real.exp_add,Real.exp_le_exp]
  have hh : ((((i+1:ℕ):ℤ)-R).natAbs:ℝ) ≤ R := Nat.cast_le.mpr (by omega)
  linarith only [mul_le_mul_of_nonneg_left hh hc.le]

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
