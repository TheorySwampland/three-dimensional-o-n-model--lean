module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Angular quadrature after the half-turn cut. A common scale
on all ray readings allows arbitrary mean-square approximation.
The same hypotheses cover the negative source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter

open Critical Critical.Interaction Filter MeasureTheory Real Set
open NonGaussian (betaChi)
open Recovery.Plane (space project mirror_preserving vacuum future)
open Critical.Rotation (Plane)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {m : MomentFamily 2} {hm : RepresentsMoments Q m}
    {ψ : Plane → ℝ} {c σ Δ s : ℝ} {X Y : Lp ℝ 2 Q.toMeasure} {N : ℕ}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}

open UniqueCFT.Modular (Cyclic standard)
open Fan (rotated total cap)
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H} {Ω : H} {l : ℝ}
    {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω} {U : Fin N → Lp ℝ 2 Q.toMeasure}

def SumAt (M : VonNeumannAlgebra H) (j : space Q →ₗᵢ[ℂ] H)
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (σ : ℝ) (V : Lp ℝ 2 Q.toMeasure) : Prop :=
  ∃ (N : ℕ) (U : Fin N → Lp ℝ 2 Q.toMeasure), 0 < N ∧
    (∀ i, Fixed (U i) Q) ∧ (∀ i, RayAction M j (U i)) ∧
    (∀ i, Tame Q.toMeasure rate σ (U i)) ∧ V = total (rotated ht (2*π) U)

def Approx (M : VonNeumannAlgebra H) (j : space Q →ₗᵢ[ℂ] H)
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (σ : ℝ) (X : Lp ℝ 2 Q.toMeasure) : Prop :=
  X ∈ closure {V | SumAt M j ht σ V}

theorem Approx.reads (a : Approx M j ht σ X) (hσ : 0 < σ) (hΩ : j (vacuum Q) = Ω)
    (he : AngleReach j (standard h h') ht) : Reads j h h' ht hr X := by
  obtain ⟨Z,hZ,hz⟩ := mem_closure_iff_seq_limit.mp a
  refine Reads.limit (fun n => ?_) (mul_pos pi_pos hσ) (fun n => ?_) hz
  · obtain ⟨_,_,hN,hf,ha,hu,heq⟩ := hZ n
    rw [heq]
    exact clipped hΩ he hN hσ hf ha hu
  obtain ⟨_,_,hN,_,_,hu,heq⟩ := hZ n
  rw [heq]
  exact Fan.total_tame hN (Fan.rotated_tame ht (2*π) hu)

theorem negative_action (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (ha : RayAction M j X) : RayAction M j (-X) := by
  intro f k b hf hk hb hL hB
  have h₁ : TraceAction M j b ((fun u => f (-u)) ∘ X) :=
    ha (hf.comp continuous_neg) hk hb (fun y x => by
      simpa only [neg_sub_neg,abs_sub_comm x y] using hL (-y) (-x)) (fun _ => hB _)
  exact h₁.congr ht ((Lp.coeFn_neg X).fun_comp f).symm
    (hf.measurable.comp (Lp.stronglyMeasurable (-X)).measurable) (fun _ => hB _)

theorem negative_fixed (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hf : Fixed X Q) : Fixed (-X : Lp ℝ 2 Q.toMeasure) Q := by
  have hh := Lp.coeFn_neg X
  exact hh.trans ((hf.fun_comp (-·)).trans (hr.quasiMeasurePreserving.ae_eq_comp hh).symm)

theorem SumAt.neg (a : SumAt M j ht σ X)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) :
    SumAt M j ht σ (-X) := by
  obtain ⟨N,U,hN,hf,ha,hu,rfl⟩ := a
  refine ⟨N,fun i => -U i,hN,fun i => negative_fixed hr (hf i),
    fun i => negative_action ht (ha i),fun i => Polar.tame_neg (hu i),?_⟩
  have he (i : Fin N) : rotated ht (2*π) (fun i => -U i) i = -rotated ht (2*π) U i :=
    map_neg (Lp.compMeasurePreservingₗᵢ ℝ _ (ht _)) _
  simp only [total,he,Finset.sum_neg_distrib,smul_neg]

theorem Approx.neg (a : Approx M j ht σ X)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) :
    Approx M j ht σ (-X) := by
  obtain ⟨Z,hZ,hz⟩ := mem_closure_iff_seq_limit.mp a
  exact mem_closure_iff_seq_limit.mpr ⟨fun n => -Z n,
    fun n => SumAt.neg (show SumAt M j ht σ (Z n) from hZ n) hr,hz.neg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
