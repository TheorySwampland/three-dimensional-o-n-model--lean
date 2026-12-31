module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Mirror
import Mathlib.Tactic.Linarith

/-! Evaluate the response against any reflected reading supported
before the cut, including a translated box with the same radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque

open QFTInfra.Foundation Filter MeasureTheory Critical
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge density enlarge)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Delete.Exterior (time_order)
open Source.Flux.Pole (mirror)
open Radial.Forecast (Experiment)
open Stress.Fixed
open scoped Topology

variable {u : Ultrafilter ℕ} {P : Fiber} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {E : Radial.Forecast.Experiment u P H} {W : Box u E.mesh.spacing} {R : ℝ} {y : H}
    {Λ : Selection.Network.Mobius.Table →ₗ[ℝ] ℝ} (h : Tested E R W y) (hR : 0 < R)
    (hl : Remote.Samples E.free E.mesh (E.X * W.placed) u Λ)

include h hR hl

theorem Tested.test {Z : Selection.Network.Mobius.Table} (hz : E.ready R Z) : Λ Z = E.test R Z y := by
  obtain ⟨Y,hy,hY⟩ := h
  obtain ⟨x,hr⟩ := hz.reads
  obtain ⟨q,d,M,hd,hq,_,hc,hs⟩ := hz
  have ht := E.cut_ratio hR
  rw [E.test_apply hR hr]
  refine hl Z _ ((Mixed.reading_pair hr hy ht).congr' ?_)
  filter_upwards [hc,hY,(time_order E.planes.top hq ht (by linarith)).1] with i h₁ h₂ h₃
  rw [← mirror E.free h₁.1 h₂.1 (dependsOn_box_mono h₃.le h₁.2.1) h₂.2.1]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Radial.Forecast.Experiment.family_apply,Pi.mul_apply,h₂.2.2]
  exact mul_right_comm ..

variable [CompleteSpace H] [CompleteSpace P.E]

theorem Tested.mean {n : ℕ} {z : Config 2 n} (hz : E.Clear R z) (η : Fin n → Mark) :
    Selection.Network.Eliminate.Origin.Cap.Traction.mean Λ E.Δ E.W η z = E.mixed R η z y := by
  obtain ⟨_,_,he⟩ := E.test_array hz
  have ht : Tendsto (fun e => (z,e)) (fine n) (𝓝 z ×ˢ fine n) :=
    tendsto_const_nhds.prodMk tendsto_id
  refine Tendsto.limUnder_eq ((E.limit hz η _).congr' ?_)
  filter_upwards [ht.eventually he] with e he'
  exact (h.test hR hl (he' η).1).symm

theorem Tested.charge_eq {D : ℝ} (hD : 32*E.b < D) (hR' : 2^14*D < R) (V : Point 2 → Point 2) :
    charge (tensorAt Λ E.Δ E.W (Fin.elim0 : Fin 0 → Mark) 0) V (enlarge D) =
      charge (E.response R (Fin.elim0 : Fin 0 → Mark) 0 y) V (enlarge D) := by
  have hd : 0 < D := by linarith only [E.positive,hD]
  have hz := E.empty_clear (t := R) (by linarith only [hD,hR',E.positive]) 0
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ Radial.Forecast.Experiment.shell D
  · have ha := Radial.Forecast.Experiment.shell_bounds hd hx
    have hm := E.collar_clear hz (by linarith only [E.positive,hD]) (fun i => Fin.elim0 i)
      (by linarith only [hd,hR']) ha.1 ha.2
    unfold density
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (_ * ·) (h.mean hR hl hm (Fin.cons (.inr (i,j)) Fin.elim0))
  have he : fderiv ℝ (enlarge D) x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp [density,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque
end
