module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The real linear map corresponding to doubling and turning
a source. The pairing holds exactly for each bounded word in
the angular quadrature. -/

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
open Fan (stations angle rotated factors total cap)
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H} {Ω : H} {l : ℝ}
    {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω} {U : Fin N → Lp ℝ 2 Q.toMeasure}

def turn (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) :
    Lp ℝ 2 Q.toMeasure →L[ℝ] Lp ℝ 2 Q.toMeasure :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (ht (-(π/2)))).toContinuousLinearMap.comp
    (ContinuousLinearMap.id ℝ _ + (Lp.compMeasurePreservingₗᵢ ℝ _ hr).toContinuousLinearMap)

theorem turn_ae (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) (X : Lp ℝ 2 Q.toMeasure) :
    ⇑(turn ht hr X) =ᵐ[Q.toMeasure]
      fun w => X (tiltField (-(π/2)) w) + X (zeroMirror (tiltField (-(π/2)) w)) := by
  have he := Lp.coeFn_compMeasurePreserving X hr
  have hf : ⇑(X + Lp.compMeasurePreserving zeroMirror hr X) =ᵐ[Q.toMeasure]
      fun w => X w + X (zeroMirror w) :=
    (Lp.coeFn_add X _).trans ((EventuallyEq.refl _ _).add he)
  exact (Lp.coeFn_compMeasurePreserving _ (ht _)).trans
    ((ht _).quasiMeasurePreserving.ae_eq_comp hf)

theorem turn_tame (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) (hX : Tame Q.toMeasure rate σ X) :
    Tame Q.toMeasure rate (2*σ) (turn ht hr X) :=
  ((Tame.add rate_pos hX (hX.comp hr)).comp (ht (-(π/2)))).congr (turn_ae ht hr X).symm

theorem half_stations (N : ℕ) :
    Before (π/2) (stations N (2*π)) ∧ After (π/2) (stations N (2*π)) := by
  have he : Ordered (stations N (2*π)) := by
    refine ⟨List.forall_mem_ofFn_iff.mpr (fun i => ?_),List.pairwise_ofFn.mpr ?_⟩
    · exact ⟨le_max_of_le_left (by positivity),max_le (by linarith only [pi_pos])
        (Stack.node_lt i.isLt).le⟩
    intro i j hij
    exact max_le_max le_rfl (Stack.node_mono N (Fin.le_iff_val_le_val.mp hij.le))
  refine ⟨⟨he,List.forall_mem_ofFn_iff.mpr fun _ => ?_⟩,⟨he,List.forall_mem_ofFn_iff.mpr fun _ => ?_⟩⟩
  · exact le_max_of_le_left (by linarith)
  exact le_max_of_le_left (by linarith)

theorem folded_product (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hl : 0 ≤ l) (hf : ∀ i, Fixed (U i) Q) :
    let L := stations N (2*π)
    let V := total (fun i => cap hl (rotated ht (2*π) U i))
    angleProduct (factors l U) (fold (π/2) L L) =ᵐ[Q.toMeasure]
      fun w => exp (turn ht hr V w) := by
  have h : ∀ i, Fixed (factors l U i) Q := fun i =>
    (hf i).fun_comp (fun x => exp (π/N * min x l))
  have ha := Fan.product_ae ht hl (2*π) U
  have hb := (ht (-(π/2))).quasiMeasurePreserving
  filter_upwards [folded ht h (π/2) (stations N (2*π)),hb.ae_eq_comp ha,
    hb.ae_eq_comp (hr.quasiMeasurePreserving.ae_eq_comp ha),
    turn_ae ht hr (total (fun i => cap hl (rotated ht (2*π) U i)))] with w h₁ h₂ h₃ h₄
  rw [h₁,h₄,exp_add]
  exact congrArg₂ (· * ·) h₂ h₃

theorem product_pair (hΩ : j (vacuum Q) = Ω) (he : AngleReach j (standard h h') ht)
    (hN : 0 < N) (hl : 0 ≤ l) (hf : ∀ i, Fixed (U i) Q) (ha : ∀ i, RayAction M j (U i))
    (hx : MemLp (fun w => exp (total (fun i => cap hl (rotated ht (2*π) U i)) w)) 2 Q.toMeasure)
    (hy : MemLp (fun w => exp (turn ht hr (total (fun i => cap hl (rotated ht (2*π) U i))) w))
      2 Q.toMeasure) :
    Pairs h h' (j (expVector hx)) (j (expVector hy)) 1 := by
  intro A hA
  have g := Fan.factors_action hN l ha
  let L := stations N (2*π)
  have hp : traceWord g (fold (π/2) L L) = j (expVector hy) := by
    refine congrArg j (congrArg (project Q) (Lp.ext ?_))
    filter_upwards [lift_ae (angleProduct_mem g (fold (π/2) L L)),lift_ae hy,
      folded_product ht hr hl hf] with w h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  rw [Complex.ofReal_one,one_mul,expect_apply,← Fan.projection_eq ht hl g hx,
    turn_word g hΩ he hA (half_stations N).1 (half_stations N).2,hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
