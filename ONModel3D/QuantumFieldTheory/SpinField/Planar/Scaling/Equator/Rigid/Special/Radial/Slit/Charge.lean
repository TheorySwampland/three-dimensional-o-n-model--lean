module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slit.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cluster.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A stress contour well below a slit is the original response
tested against its heated vacuum vector. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Experiment

open QFTInfra.Foundation QFTInfra.CFT Critical Filter MeasureTheory NonGaussian
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive
open Thermal.Exclusion.Detection.Positive.Cross.Ratio (frame)
open Thermal.Exclusion.Detection.Positive.Disk (origin)
open Thermal.Exclusion.Detection.Positive.Disk.Slit (Lift atTime)
open Thermal.Exclusion.Delete.Exterior (Motion radius_limit)
open Flux (charge enlarge density)
open scoped Topology

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Experiment u P H) {s a R D : ℝ} {G : Motion P} {T : P.E →L[ℝ] P.E}
    (L : Lift (frame E.C G a) E.N a T)
    {o : P.E} (ho : Disk.Cone.Realizes (frame E.C G a) (fun _ => origin) o)
    {Λ : Table →ₗ[ℝ] ℝ}

include ho in
theorem slit_test (ha : 0 < a) (hs : 0 < s) (hr : R ≤ s)
    (h : Remote.Samples E.free E.mesh (E.X * (E.slitBox L ha hs).placed) u Λ)
    {Z : Table} (hz : E.ready R Z) :
    Λ Z = E.test R Z (E.p (s-R) (E.j (G.L a (T o)))) := by
  have ht := E.join_limit hr (q := E.cut s) (E.cut_ratio hs)
    (Y := L.sample) L.upper (Disk.Slit.scaled ha (L.zero ho)) hz
  refine h Z _ (ht.congr fun i => ?_)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [family_apply,Pi.mul_apply,slit_placed]
  exact mul_right_comm ..

variable [CompleteSpace H]

include ho in
theorem slit_mean (ha : 0 < a) (hs : 0 < s) (hr : R ≤ s)
    (h : Remote.Samples E.free E.mesh (E.X * (E.slitBox L ha hs).placed) u Λ)
    {n : ℕ} {z : Config 2 n} (hz : E.Clear R z) (η : Fin n → Mark) :
    mean Λ E.Δ E.W η z = E.mixed R η z (E.p (s-R) (E.j (G.L a (T o)))) := by
  obtain ⟨_,_,he⟩ := E.test_array hz
  have hy : Tendsto (fun e => (z,e)) (fine n) (𝓝 z ×ˢ fine n) :=
    tendsto_const_nhds.prodMk tendsto_id
  refine Tendsto.limUnder_eq ((E.limit hz η _).congr' ?_)
  filter_upwards [hy.eventually he] with e he'
  exact (E.slit_test L ho ha hs hr h (he' η).1).symm

include ho in
theorem slit_charge (ha : 0 < a) (hs : 0 < s) (hr : R ≤ s)
    (h : Remote.Samples E.free E.mesh (E.X * (E.slitBox L ha hs).placed) u Λ)
    (hD : 32*E.b < D) (hR : 2^14*D < R) (V : Point 2 → Point 2) :
    charge (tensorAt Λ E.Δ E.W (Fin.elim0 : Fin 0 → Mark) 0) V (enlarge D) =
      charge (E.response R (Fin.elim0 : Fin 0 → Mark) 0 (E.p (s-R) (E.j (G.L a (T o)))))
        V (enlarge D) := by
  have hd : 0 < D := by linarith only [E.positive,hD]
  have hz := E.empty_clear (t := R) (by linarith only [hD,hR,E.positive]) 0
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ shell D
  · have hp := shell_bounds hd hy
    have hm := E.collar_clear hz (by linarith only [E.positive,hD]) (fun i => Fin.elim0 i)
      (by linarith only [hd,hR]) hp.1 hp.2
    unfold density
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (_ * ·) (E.slit_mean L ho ha hs hr h hm (Fin.cons (.inr (i,j)) Fin.elim0))
  have he : fderiv ℝ (enlarge D) y = 0 := image_eq_zero_of_notMem_tsupport hy
  simp [density,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Experiment
end
