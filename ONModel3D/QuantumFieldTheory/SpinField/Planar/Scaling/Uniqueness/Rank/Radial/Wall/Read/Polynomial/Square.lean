module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Polynomial.Cap


/-! A monomial has a controlled second moment under actual field
realization by listing each of its tests twice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic probe Vector Test)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}


variable {n : ℕ} {v : Magnetic Q} {G : Field 2 → ℝ} {hS : IsRawField S}

def reading (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (hG : Continuous G) (b : Spacing) : Thermal.Bond.Observable :=
  ⟨fun σ => G ((probeUnit ν S f b).val • S b σ),hG.comp ((lattice_scaled hS (probeUnit ν S f)).continuous b)⟩

theorem reading_square (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (hG : Continuous G) (b : Spacing) :
    ‖vector ν (reading ν hS f hG b)‖^2 =
      ∫ ω, G ω ^ 2 ∂(law ν S (probeUnit ν S f) b).toMeasure := by
  erw [← real_inner_self_eq_norm_sq,vector,ContinuousMap.inner_toLp,law,
    ProbabilityMeasure.toMeasure_map,integral_map
      ((lattice_scaled hS (probeUnit ν S f)) b).1.aemeasurable
      (hG.pow 2).aestronglyMeasurable]
  simp only [starRingEnd_apply,star_trivial,sq]
  rfl

theorem reading_cost (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (hG : Continuous G) (b : Spacing) (k : ℕ) :
    ‖vector ν (reading ν hS f hG b) - Thermal.Bond.read ν hS f b (cap hG k)‖^2 ≤
       ‖vector ν (reading ν hS f hG b)‖^2 - ‖Thermal.Bond.read ν hS f b (cap hG k)‖^2 := by
  let X := reading ν hS f hG b
  let Y := Thermal.Bond.sample ν hS f b (cap hG k)
  have hi (H : Thermal.Bond.Observable) : Integrable (fun σ => H σ * H σ) ν.toMeasure :=
    (H.continuous.mul H.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  change ‖vector ν X - vector ν Y‖^2 ≤ ‖vector ν X‖^2 - ‖vector ν Y‖^2
  rw [vector,vector,← map_sub]
  simp only [← real_inner_self_eq_norm_sq,ContinuousMap.inner_toLp,starRingEnd_apply,star_trivial]
  rw [← integral_sub (hi X) (hi Y)]
  refine integral_mono (hi (X-Y)) ((hi X).sub (hi Y)) fun σ => ?_
  have hd := cap_cost hG k ((probeUnit ν S f b).val • S b σ)
  simp only [sq] at hd
  exact hd

theorem product_square (T : Fin n → SpinTest 2) (w : ℝ)
    (hg : ∀ ω, G ω = ∏ i, w * ω (T i)) (μ : FieldLaw 2) :
    (∫ ω, G ω ^ 2 ∂μ.toMeasure) =
      (w^n)^2 * mixedMoment μ (Fin.append T T) := by
  rw [mixedMoment,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [hg,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mul_pow,Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,sq]

theorem read_limit (hS : IsRawField S) (h : Uniqueness.Realizes ν S f u Q)
    (hG : Continuous G) (he : ⇑v =ᵐ[Q.toMeasure] G)
    (T : Fin n → SpinTest 2) (w : ℝ) (hg : ∀ ω, G ω = ∏ i, w * ω (T i)) :
    Tendsto (fun i => ‖vector ν (reading ν hS f hG (reciprocal (u i) (h.pos i)))‖^2)
      atTop (𝓝 (‖v‖^2)) := by
  simp only [reading_square,field_square he,product_square T w hg]
  exact (h.limit.2 _ (Fin.append T T)).2.2.const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
