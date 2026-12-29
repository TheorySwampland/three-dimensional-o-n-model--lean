module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Analytic
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Density

/-! The actual ordered time-zero readings at separated Euclidean times recover the magnetic kernel. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Collision
open Critical.Rotation (Plane productTest productTest_apply)
open Probe (placed)
open Recovery.Plane (space)
open Selection.Letter.Packet.Field.Annulus (move)
open QFTInfra.WightmanAxiom
open NonGaussian.Charge.Truncation (clip)
open scoped ContDiff Topology BigOperators

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {ν : State} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    {z : Spacing → Spacing} {q : ℝ} {k : ℕ}

private theorem separated_integrable {K : Kernel 2} (hK : RepresentsSeparated M K)
    (l : Fin k → Fin 2) (F : Fin k → RealTest)
    (hc : ∀ i, HasCompactSupport ⇑(F i)) (hs : FirstZero.Ball.Separate F) :
    Integrable (fun x => K k l x * ∏ i, F i (x i)) := by
  obtain ⟨_,hC,hD⟩ := NonGaussian.Wick.separated_tensor F hc hs (productTest F) (productTest_apply F)
  have hi := ((hK k l).2 (productTest F) hC (Set.disjoint_left.mpr fun _ hx hy => hD hx hy)).1
  simpa only [RCLike.re_eq_complex_re,productTest_apply,← Complex.ofReal_mul,Complex.ofReal_re] using hi.re

theorem kernel_word_limit {K : Kernel 2} (hm : RepresentsMoments Q M) (hK : RepresentsSeparated M K)
    (l : Fin k → Fin 2) {t : Fin k → ℝ} (ht : Function.Injective t)
    {ψ : Fin k → Plane → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hc : ∀ i, HasCompactSupport (ψ i)) :
    Tendsto (fun n => ∫ w, ∏ i, w (componentTest (l i)
      (placed (slabTest n (hψ i) (hc i)) (t i))) ∂Q.toMeasure)
      atTop (𝓝 (planeIntegral (K k l) ψ t)) := by
  have hKc := (hK k l).1.continuousOn
  have hF : ContinuousOn (planeIntegral (K k l) ψ) {u : Fin k → ℝ | Function.Injective u} :=
    fun u hu => (planeIntegral_continuousAt hKc (fun i => (hψ i).continuous) hc hu).continuousWithinAt
  refine (time_average_limit (isOpen_injective_times k) hF ht).congr' ?_
  filter_upwards [placed_eventually_separate hψ hc ht] with n hn
  let F (i : Fin k) := placed (slabTest n (hψ i) (hc i)) (t i)
  have hC := placed_compact hψ hc n t
  have hi := separated_integrable hK l F hC hn
  exact ((FirstZero.Ball.reading hm hK l F hC hn).trans
    (slab_integral hψ hc (K k l) n t hi)).symm

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : Reconstructs Q M W)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ s > (0 : ℝ), line Q s ≤ line Q 1 * s ^ (-q))
    (l : Fin k → Fin 2) {t : Fin k → ℝ} (ht : StrictMono t)
    {ψ : Fin k → Plane → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hc : ∀ i, HasCompactSupport (ψ i))
    (hn : ∀ i x, 0 ≤ ψ i x) {Y : Fin k → space Q} {X : Fin k → Field 2 → ℝ}
    (hY : ∀ i, Tendsto (fun n => Color.fieldLeg hm.1 (l i) (slabTest n (hψ i) (hc i)))
      atTop (𝓝 (Y i).val))
    (hX : ∀ i, ⇑(Y i).val =ᵐ[Q.toMeasure] fun w => (X i w : ℂ))

include hν hS ha hl hp hQ hq h₂ hy hd ht hn hY hX in
/-- The separated Euclidean moment of the actual plane traces is the spatial integral of the magnetic kernel. -/
theorem separated_moment :
    Integrable (fun w => ∏ i, X i (move (Pi.single 0 (t i)) w)) Q.toMeasure ∧
    (∫ w, ∏ i, X i (move (Pi.single 0 (t i)) w) ∂Q.toMeasure) =
      ∫ x : Fin k → Plane,
        Equator.Magnetic.kernel Q k l (fun i => Reading.event.symm (t i,x i)) * ∏ i, ψ i (x i) := by
  obtain ⟨_,hk,_⟩ := FirstZero.Ball.exists_analytic hm
  have hK := Equator.Magnetic.represents hm.1 hk
  obtain ⟨hi,hu⟩ := placed_moment_limit hν hS ha hl hp hQ hm.1 hq h₂ hy hd l t hψ hc hn hY hX
  have hv := kernel_word_limit hm.1 hK l ht.injective hψ hc
  exact ⟨hi,tendsto_nhds_unique hu hv⟩

include hν hS ha hl hp hQ hq h₂ hy hd ht hn hY hX in
/-- The same magnetic kernel integral is the limit of the moments of bounded real truncations. -/
theorem separated_moment_clip :
    Tendsto (fun c : ℝ => ∫ w, ∏ i, clip c (X i (move (Pi.single 0 (t i)) w)) ∂Q.toMeasure)
      atTop (𝓝 (∫ x : Fin k → Plane,
        Equator.Magnetic.kernel Q k l (fun i => Reading.event.symm (t i,x i)) * ∏ i, ψ i (x i))) := by
  obtain ⟨hi,he⟩ := separated_moment hν hS ha hl hp hQ hm hq h₂ hy hd l ht hψ hc hn hY hX
  rw [← he]
  refine integral_product_clip ?_ hi
  intro i
  have hh := placed_inMeasure hν hS ha hl hm.1 (l i) (t i) (hY i) (hX i)
  exact hh.aestronglyMeasurable fun _ => (continuous_eval_const _).aestronglyMeasurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord
end
