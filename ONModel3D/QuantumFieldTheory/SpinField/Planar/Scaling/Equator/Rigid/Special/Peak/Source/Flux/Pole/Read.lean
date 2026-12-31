module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slit.Charge
import Mathlib.Tactic.Linarith

/-! A plane reading evaluates the full remote response after
the far observable has been reflected about the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open QFTInfra.Foundation Critical NonGaussian Filter MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Stress.Fixed Stress.Fixed.Construction
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing (Priced)
open Thermal.Exclusion.Delete.Exterior (time_order)
open Peak.Wall.Width (Reading)
open Insertion (axisSite axisPoint)
open Radial.Forecast (Experiment)
open scoped Topology InnerProductSpace

variable {u : Ultrafilter ℕ} {P : Fiber}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Radial.Forecast.Experiment u P H) {p : ℕ → ℕ} {R v B : ℝ} {Y : ℕ → Observable}
    (hR : 0 < R) (hv : 0 < v) (hp : Tendsto (fun i => (p i : ℝ)/E.N i) u (𝓝 v))
    (hprice : Priced ↑u p Y B)

open StatisticalMechanics
open Mixing (borel bounded_square)
open Stiffness.Markov (lower integral_mirror_mul)
open CenterPlane (measurable_observed)

theorem mirror {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Z : Observable} {q : ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hx : IsBoundedObservable X)
    (hz : IsBoundedObservable Z) (hs : DependsOn X (box q : Set Site))
    (ht : DependsOn Z (box q : Set Site)) :
    Gap.pairing ν X (fun σ => Z (σ ∘ axisReflection 2 (2 * (q:ℤ)))) =
      ⟪borel q X,borel q Z⟫_ℝ := by
  have hav {A : Observable} (h : DependsOn A (box q : Set Site)) :
      DependsOn A (lower 2 (q : ℤ)) := h.mono fun _ he => (Displacement.coord_le he 2).2
  rw [Gap.pairing, free_unique hν NonGaussian.Threshold.free_at_chi,
    Thermal.Dose.Transport.Physical.Sample.inner_borel hx hz]
  refine Eq.trans ?_ (integral_mirror_mul NonGaussian.Threshold.betaChi_pos
    Positive.Transfer.phase (bounded_square hz) (measurable_observed hz.1 (hav ht)).stronglyMeasurable
    (bounded_square hx) (measurable_observed hx.1 (hav hs)).stronglyMeasurable)
  exact integral_congr_ae (.of_forall fun σ => mul_comm _ _)

variable {Λ : Table →ₗ[ℝ] ℝ} {y : H}
    (hsmall : 32*v ≤ R) (hy : Reading E.C E.N E.j Y R y)
    (h : Remote.Samples E.free E.mesh (E.X * (reflect E hR hv hp hprice).placed) u Λ)

include hsmall hy h

theorem remote_test {Z : Table} (hz : E.ready R Z) : Λ Z = E.test R Z y := by
  obtain ⟨x,hr⟩ := hz.reads
  obtain ⟨q,d,M,hd,hq,_,hc,hl⟩ := hz
  have ht := E.cut_ratio hR
  rw [E.test_apply hR hr]
  refine h Z _ ((Mixed.reading_pair hr hy ht).congr' ?_)
  filter_upwards [hc,hprice,(time_order E.planes.top hq ht (by linarith)).1,
    (time_order E.planes.top hp ht (by linarith)).1] with i h₁ h₂ h₃ h₄
  rw [← mirror E.free h₁.1 h₂.1 (dependsOn_box_mono h₃.le h₁.2.1)
    (dependsOn_box_mono h₄.le h₂.2.1)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Experiment.family_apply,Pi.mul_apply,reflect_placed]
  exact mul_right_comm ..

open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge density enlarge)
open Radial.Forecast.Experiment (shell_bounds)
variable [CompleteSpace H] [CompleteSpace P.E]

theorem remote_mean {n : ℕ} {z : Config 2 n} (hz : E.Clear R z) (η : Fin n → Mark) :
    Selection.Network.Eliminate.Origin.Cap.Traction.mean Λ E.Δ E.W η z = E.mixed R η z y := by
  obtain ⟨_,_,he⟩ := E.test_array hz
  have ht : Tendsto (fun e => (z,e)) (fine n) (𝓝 z ×ˢ fine n) :=
    tendsto_const_nhds.prodMk tendsto_id
  refine Tendsto.limUnder_eq ((E.limit hz η _).congr' ?_)
  filter_upwards [ht.eventually he] with e he'
  exact (remote_test E hR hv hp hprice hsmall hy h (he' η).1).symm

theorem remote_charge {D : ℝ} (hD : 32*E.b < D) (hR' : 2^14*D < R)
    (V : Point 2 → Point 2) :
    charge (tensorAt Λ E.Δ E.W (Fin.elim0 : Fin 0 → Mark) 0) V (enlarge D) =
      charge (E.response R (Fin.elim0 : Fin 0 → Mark) 0 y) V (enlarge D) := by
  have hd : 0 < D := by linarith only [E.positive,hD]
  have hz := E.empty_clear (t := R) (by linarith only [hD,hR',E.positive]) 0
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ Experiment.shell D
  · have ha := shell_bounds hd hx
    have hm := E.collar_clear hz (by linarith only [E.positive,hD]) (fun i => Fin.elim0 i)
      (by linarith only [hd,hR']) ha.1 ha.2
    unfold density
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (_ * ·) (remote_mean E hR hv hp hprice hsmall hy h hm (Fin.cons (.inr (i,j)) Fin.elim0))
  have he : fderiv ℝ (enlarge D) x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp [density,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
