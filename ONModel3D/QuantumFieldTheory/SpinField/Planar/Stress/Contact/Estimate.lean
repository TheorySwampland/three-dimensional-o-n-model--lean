module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Bottom

/-! An estimate for every dyadic layer. On a nonterminal layer one uses
the exterior wall. The terminal layer uses the marked magnetic estimate,
which also covers exact coincidences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction
open NonGaussian

namespace ContactGrid

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {a : ℕ → Spacing}
    {D : Calibration} {W : Part → Width} {b : Spacing}

open WallGate (Cost)

variable {L ζ R d U C C' ε F H : ℝ} {j : ℕ} {T : Tensor} {X : Observable}
    {bottom : Bool}

theorem LayerEstimate.mono (h : LayerEstimate ν X z n b R d ζ C j bottom)
    (hc : C ≤ C') : LayerEstimate ν X z n b R d ζ C' j bottom := by
  intro x Y g l u A hy hu hf
  have hp := shellSize_pos j
  exact (h x Y g l u A hy hu hf).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (hy.cost_nonneg d)

theorem bottom_estimate (hD : Calibrated ν Δ B z D)
    (ha : Vanishing a) (hζ : 0 < ζ) (hL : 1 ≤ L)
    (hm : ∃ U : ℝ, 0 < U ∧ ∀ᶠ b : Spacing in atBot, MarkedEstimate ν z n b R d U)
    (T : Tensor) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ j w,
      AtLayer (stopRadius L (a k) D k (fun _ => w)) j true →
        LayerEstimate ν (readTensor Δ B z D (a k) k T (fun _ => w)) z n (a k) R d ζ C j true := by
  obtain ⟨C, hC, hc⟩ := bottom_part_estimate hD ha hζ hL hm T .diagonal
  obtain ⟨E, hE, he⟩ := bottom_part_estimate hD ha hζ hL hm T .shear
  refine ⟨C + E, add_pos hC hE, ?_⟩
  filter_upwards [hc, he] with k hk hk' j w hj
  have hb (c : Part) := IsBoundedObservable.of_continuous
    (readPart_continuous Δ B z D (a k) k T c w)
  exact LayerEstimate.add (hb .diagonal) (hb .shear) (hk j w hj) (hk' j w hj)

theorem layer_estimate
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε F) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (he : ∃ H : ℝ, 0 < H ∧ ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, 8*r ≤ m →
      Cost betaChi (box m \ box (4*r)) (box m \ box (8*r)) (cubeWall (4*r+1)) H)
    (ha : Vanishing a) (hT : T.IsSymm) (hζ : 0 < ζ)
    (n : ℕ) (hd : Δ < d) (hd' : d < 1) (hR : 0 < R) :
    ∀ᶠ L : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ j bottom w,
      AtLayer (stopRadius L (a k) D k (fun _ => w)) j bottom →
        LayerEstimate ν (readTensor Δ B z D (a k) k T (fun _ => w)) z n (a k) R d ζ C j bottom := by
  have hp := packet_comparison hν hS h hc he n hd hd' hR
  have hm := marked_estimate hν hS h n hd hd' hR
  filter_upwards [outer_estimate hD hε hf hs ha hT hζ hp, eventually_ge_atTop 1]
    with L ho hL
  obtain ⟨C, hC, hc⟩ := ho
  obtain ⟨E, hE, he⟩ := bottom_estimate hD ha hζ hL hm T
  refine ⟨max C E, hC.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hc, he] with k hk hk' j bottom w hj
  cases bottom
  · exact (hk j (fun _ => w) hj).mono (le_max_left _ _)
  · exact (hk' j w hj).mono (le_max_right _ _)

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
