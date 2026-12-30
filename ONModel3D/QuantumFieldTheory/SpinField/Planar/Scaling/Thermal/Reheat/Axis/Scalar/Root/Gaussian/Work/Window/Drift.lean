module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Scale.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Ratio
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Point.Grid

/-! Read the moving spin words along a thermal realization at a finer mesh than the window pitch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open NonGaussian QFTInfra.Foundation
open FirstZero
open FirstZero.Ball (RealWord)
open Stress.Shear.Net.Law
open Selection.Network.Eliminate.Origin.Cap.Traction (smoothed smoothed_motion derived places weigh drift_sum)
open Equator.Trace.Source.Local.Report.External.Shell (drift)
open Selection.Observation.Estimate.Ward.Detector (point)

variable {S : LatticeFamily} {Q : FieldLaw 2} {m : ℕ} {f : Fin m → RealTest}

theorem word_limit {X : ℕ → FieldLaw 2} (hm : ∀ n, RegularLaw (X n))
    (hl : HasFieldLimit atTop X Q) (l : Fin m → Fin 2) {g : ℕ → Fin m → RealTest}
    (hg : ∀ i, Limit.Motion (fun n => g n i) (f i)) :
    Tendsto (fun n => RealWord (X n) l (g n)) atTop (𝓝 (RealWord Q l f)) := by
  obtain ⟨P,c,B,hP,hq,hp⟩ := (Limit.joint hm hl l hg).path
  let p : MvPolynomial (Fin m) ℝ := ∏ i : Fin m, MvPolynomial.X i
  have ht := hP.tendsto_integral (Read.polynomial_tame hP p)
  have hc : Continuous fun x : Fin m → ℝ => MvPolynomial.eval x p :=
    MvPolynomial.continuous_eval p
  have he (μ : FieldLaw 2) (u : Fin m → RealTest) :
      (∫ x, MvPolynomial.eval x p ∂(Limit.project μ l u).toMeasure) = RealWord μ l u := by
    rw [Limit.project_integral l u hc]
    simp only [p,map_prod,MvPolynomial.eval_X]
    rfl
  rw [hq,he] at ht
  exact ht.congr' (hp.mono fun n hn => by rw [hn,he])

theorem Sequence.drift_limit (q : Sequence S Q) (hS : IsRawField S)
    (l : Fin m → Fin 2) (hf : ∀ i, HasCompactSupport ⇑(f i)) (v : Config 2 m)
    {s : ℕ → ℕ} {h : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hp : ∀ t, 0 < h t) (ht : Tendsto h atTop (𝓝 0))
    (hrel : Tendsto (fun t => (mesh (q.n (s t))).val / h t) atTop (𝓝 0)) :
    Tendsto (fun t => ∑ x ∈ places (mesh (q.n (s t))) hf,
      weigh (mesh (q.n (s t))) f x * drift (XY.freeState (q.b (s t))) (fun _ => q.z (s t))
        (q.n (s t)) (h t) (point (mesh (q.n (s t))) ∘ x) v l)
      atTop (𝓝 (-∑ k, RealWord Q l (Motion.slot f v k))) := by
  let a (t : ℕ) := mesh (q.n (s t))
  let X (t : ℕ) := law (XY.freeState (q.b (s t))) S (fun _ => q.z (s t)) (a t)
  have hr := Infrared.Transit.Grid.subsequence q.real hs
  have hm (t) : RegularLaw (X t) := Length.Newton.Reconstruction.law_regular
    (Length.Return.Active.band _) hS _ _
  have he (k : Fin m) : derived f v k = Motion.slot f v k :=
    funext fun i => SchwartzMap.ext (Selection.Network.Eliminate.Origin.Cap.Traction.slot_derived f v k i)
  have hw (k : Fin m) := word_limit hm hr.field l (g := fun t => smoothed (a t) (h t) hf v k)
    (fun i => smoothed_motion hf v hp ht (β := a) hr.fine hrel k i)
  simp_rw [he] at hw
  refine (tendsto_finsetSum Finset.univ (fun k _ => hw k)).neg.congr fun t => ?_
  rw [drift_sum hS (fun _ => q.z (s t)) (h t) hf l v]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
  unfold X
  rw [RealWord,law,(lattice_scaled hS (fun _ => q.z (s t))).mixedMoment_map]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
