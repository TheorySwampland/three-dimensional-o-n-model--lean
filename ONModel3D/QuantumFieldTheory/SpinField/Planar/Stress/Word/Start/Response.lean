module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Start.Geometry

/-! # Response of a six-pair template to a fixed exterior magnetic pair -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Start

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ}

/-- A fixed physical splitting, with all four spins in the current magnetic unit. -/
def splitReading (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (m : ℕ+) (c : Part) (R : ℕ+) : ℝ :=
  let t := inverseWidth m
  let a := ratioMesh t R
  let x := (m.val * R.val) • ray c
  (-(3 * Δ) / (8 * Real.pi * B)) * ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) *
    ∑ j : Fin 3, ∑ s : Bool, weight (polarization c) j s * ∑ i : Fin 2,
      (z a).val ^ 4 * spinMoment ν ![i, i, 0, 0]
        ![offset R.val j s, -(offset R.val j s), x, -x]

/-- Read the separated four-point kernel, keeping the magnetic labels in order. -/
theorem splitReading_limit (h : HasSpinKernelLimit ν z K 4)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (Δ B : ℝ) (m : ℕ+) (c : Part)
    (hs : Real.sqrt 2 * (inverseWidth m).val < radius (rayPoint c)) :
    Tendsto (splitReading ν Δ B z m c) atTop
      (𝓝 (splitStress G Δ B (Real.sqrt 2 * (inverseWidth m).val) (polarization c) 0
        ![.inl 0, .inl 0] ![rayPoint c, -rayPoint c])) := by
  have hp : 0 < Real.sqrt 2 * (inverseWidth m).val :=
    mul_pos (by positivity) (inverseWidth m).property
  have hg (j : Fin 3) (s : Bool) (i : Fin 2) :
      let v := (Real.sqrt 2 * (inverseWidth m).val) • faceDirection j s
      G 4 ![.inl i, .inl i, .inl 0, .inl 0] ![v, -v, rayPoint c, -rayPoint c] =
        K 4 ![i, i, 0, 0] ![v, -v, rayPoint c, -rayPoint c] := by
    have hl : Sum.inl (β := Tensor) ∘ ![i, i, 0, 0] = ![.inl i, .inl i, .inl 0, .inl 0] := by
      funext a
      fin_cases a <;> rfl
    rw [← hl]
    exact hm _ _ (quartet_distinct hp hs j s)
  have ht := tendsto_finsetSum Finset.univ fun j _ =>
    tendsto_finsetSum Finset.univ fun s _ =>
      (tendsto_finsetSum Finset.univ fun i _ => quartet_limit h m c hs j s i).const_mul
        (weight (polarization c) j s)
  unfold splitReading splitStress
  simp only [zero_add, zero_sub]
  refine Tendsto.const_mul _ ?_
  convert ht using 2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => hg j s i)

/-- Signed continuum response in the antipodal unit. -/
def response (G : ScalarStressKernel 2 (Fin 2)) (K : Kernel 2) (Δ B : ℝ)
    (c : Part) (h : ℝ) : ℝ :=
  -probePrefactor Δ c *
    (splitStress G Δ B h (polarization c) 0 ![.inl 0, .inl 0] ![rayPoint c, -rayPoint c] /
      K 2 ![0, 0] ![rayPoint c, -rayPoint c])

/-- The Ward sign and the sign in the fixed observable cancel. -/
theorem response_limit (hs : HasPointSplitting G Δ B) (ht : HasStressThreePoint G Δ)
    (hK : UnitTwoPoint K Δ) (hd : 0 < Δ) (c : Part) :
    Tendsto (response G K Δ B c) (𝓝[>] 0) (𝓝 1) := by
  have hu : Tendsto (fun h => splitStress G Δ B h (polarization c) 0 ![.inl 0, .inl 0]
      ![rayPoint c, -rayPoint c]) (𝓝[>] 0)
      (𝓝 (G 3 ![.inr (polarization c), .inl 0, .inl 0] ![0, rayPoint c, -rayPoint c])) :=
    hs 2 ![.inl 0, .inl 0] ![rayPoint c, -rayPoint c] 0 (rayPoint_triple_injective c)
      (polarization c) (polarization_symm c)
  have hn : probePrefactor Δ c *
      (G 3 ![.inr (polarization c), .inl 0, .inl 0] ![0, rayPoint c, -rayPoint c] /
        K 2 ![0, 0] ![rayPoint c, -rayPoint c]) = -1 :=
    antipodal_normalization ht hK hd c 0
  have hv := (hu.div_const (K 2 ![0, 0] ![rayPoint c, -rayPoint c])).const_mul
    (-(probePrefactor Δ c))
  rw [neg_mul, hn, neg_neg] at hv
  exact hv

theorem width_limit :
    Tendsto (fun m : ℕ+ => Real.sqrt 2 * (inverseWidth m).val) atTop (𝓝[>] 0) := by
  have hr := ratioMesh_vanishing (⟨1, one_pos⟩ : Spacing)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m =>
    mul_pos (by positivity) (inverseWidth m).property⟩
  simpa only [ratioMesh, inverseWidth, one_mul, mul_zero] using hr.const_mul (Real.sqrt 2)

end Start

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
