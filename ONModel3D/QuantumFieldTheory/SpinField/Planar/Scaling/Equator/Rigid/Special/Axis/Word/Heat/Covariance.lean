module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Heat.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabTrace
import Mathlib.Order.Filter.AtTopBot.Prod

/-! The repeated observations used in Wick comparison may have equal
times. Their limiting covariance is the same continuous plane pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Filter MeasureTheory NonGaussian Margin
open Critical.Rotation (Plane)
open NonGaussian.Pairing (axisKernel)
open Recovery.Plane (stationary)
open Recovery.Plane.Embedding (pull)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped ContDiff Topology InnerProductSpace

variable {Q : FieldLaw 2} {M : MomentFamily 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {z : Spacing → Spacing} {ψ : Plane → ℝ} {q : ℝ}

def placed (F : RealTest) (t : ℝ) : RealTest := F.compSubConstCLM ℝ (Pi.single 0 t)

theorem placed_apply (i : Fin 2) (F : RealTest) (t : ℝ) (w : Field 2) :
    w (componentTest i (placed F t)) = move (Pi.single 0 t) w (componentTest i F) := by
  change _ = w ((componentTest (N := 2) i F).compSubConstCLM ℝ (Pi.single 0 t))
  apply congrArg w
  exact SchwartzMap.ext fun _ => rfl

theorem placed_nonneg (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hp : ∀ x, 0 ≤ ψ x) (m : ℕ) (t : ℝ) (x : QFTInfra.Foundation.Point 2) :
    0 ≤ placed (slabTest m hψ hc) t x := by
  rw [placed,SchwartzMap.compSubConstCLM_apply,slabTest,Reading.test_apply,slab]
  exact mul_nonneg (slabTime_nonneg _ _) (hp _)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))

include hν hS ha hl

theorem placed_pair (hm : RepresentsMoments Q M) (F : RealTest) (s t : ℝ) :
    (windowPair Q 0 (placed F s) (placed F t) : ℂ) =
      ⟪fieldLeg hm F,pull (stationary hν hS ha hl (Pi.single 0 (t-s))) (fieldLeg hm F)⟫_ℂ := by
  have he : placed F t = placed (placed F (t-s)) s := by
    apply SchwartzMap.ext
    intro x
    simp only [placed,SchwartzMap.compSubConstCLM_apply,sub_sub,← Pi.single_add,
      add_sub_cancel]
  rw [← fieldLeg_inner hm,he]
  unfold placed
  rw [← fieldLeg_timeShift hν hS ha hl,← fieldLeg_timeShift hν hS ha hl hm _ s,
    LinearIsometry.inner_map_map,fieldLeg_timeShift hν hS ha hl hm F (t-s)]

theorem slab_cov (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ t > (0:ℝ), line Q t ≤ line Q 1 * t ^ (-q))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {k : ℕ} (t : Fin k → ℝ) (i j : Fin k) :
    Tendsto (fun m => axisKernel Q (fun r => placed (slabTest m hψ hc) (t r)) i j)
      atTop (𝓝 (Transfer.planePair Q ψ ψ (t j - t i))) := by
  have ht := (Transfer.planePair_slab_limit hν hS hp hQ hq h₂ hy hd
    hψ.continuous hψ.continuous hc hc (t j - t i)).comp tendsto_atTop_diagonal
  refine ht.congr fun m => ?_
  apply Complex.ofReal_injective
  exact (fieldLeg_slab_timeShift_pair hν hS ha hl hp hQ hm hψ hc hψ hc
    (t j - t i) m m hq h₂ hy hd).symm.trans (placed_pair hν hS ha hl hm _ (t i) (t j)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
