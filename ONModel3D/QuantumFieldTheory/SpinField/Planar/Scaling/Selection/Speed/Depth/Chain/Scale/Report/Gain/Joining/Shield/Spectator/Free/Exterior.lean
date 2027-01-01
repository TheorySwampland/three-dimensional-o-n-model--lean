module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the exterior cylinder estimate once to all roots, using the ordinary positions of their actual magnetic polynomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Recovery.Strong.Exterior (Cylinder)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

variable {T W : Table} {U V : Set (Point 2)} {M N : ℝ}

open Mobius.Table (place push_push push_id)

theorem replace_center (v : Point 2) (h : T ∈ Clean U) : place v (place (-v) T) = T := by
  rw [place,place,push_push]
  exact push_id h (fun x _ => neg_add_cancel_right x v) (fun _ _ => one_mul _)

theorem exterior (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) :
    ∃ C > (0:ℝ), ∀ {ι : Type} (J : Finset ι) (v : ι → Point 2) (r M : ι → ℝ) (T : ι → Table)
      {Δ : ℝ}, (∀ i ∈ J, 0 < r i) →
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → 200*(r i + r j) < QFTInfra.Foundation.radius (v i - v j)) →
      (∀ i ∈ J, T i ∈ Clean (Ball (v i) (r i))) →
      (∀ i ∈ J, Moved hν S p Q Δ (T i) (v i) (r i) (M i)) →
      ∀ {O : Set (Point 2)}, (∀ i ∈ J, ∀ y ∈ O, 4 * r i ≤ dist y (v i)) →
      ∀ (m : Mesh ν S p Q 1) {Y : Field 2 → ℝ},
        Cylinder O Y → (∀ ω, |Y ω| ≤ 1) → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          |Zoom.response ν S (axialUnit hν) m.spacing (m.read hν (∏ i ∈ J, T i)) Y j| ≤
            C^J.card * (∏ i ∈ J, M i) + ε := by
  obtain ⟨C,hC,h⟩ := Zoom.observed_mesh
  refine ⟨C,hC,?_⟩
  intro ι J v r M T Δ hr hd hc hm O ho m Y hY hy ε hε
  let e := J.equivFin.symm
  let z i := place (-(v i)) (T i)
  have hz (i) (hi : i ∈ J) := price hS hp (hr i hi) (hc i hi) (hm i hi)
  have hs (i j : Fin J.card) (hij : i ≠ j) :
      10 * (2*r (e i) + 2*r (e j)) < dist (v (e i)) (v (e j)) := by
    have ha := hd _ (e i).property _ (e j).property (fun he => hij (e.injective (Subtype.ext he)))
    have hb := Collision.Ring.radius_le_two_norm (v (e i) - v (e j))
    rw [Stress.Geometry.interaction_radius] at hb
    rw [dist_eq_norm]
    linarith only [ha,hb,hr _ (e i).property,hr _ (e j).property]
  have hh := h hν hS hQ (fun i => v (e i)) (fun i => 2*r (e i)) (fun i => M (e i))
    (fun i => z (e i)) (fun i => mul_pos two_pos (hr _ (e i).property))
    (fun i => (hz _ (e i).property).1) hs (fun i => (hz _ (e i).property).2) m (axialUnit hν)
    hY hy (fun i y hy' => by linarith only [ho _ (e i).property y hy']) ε hε
  have he : (∏ i : Fin J.card, place (v (e i)) (z (e i))) = ∏ i ∈ J, T i := by
    rw [prod_congr rfl (fun i _ => replace_center _ (hc _ (e i).property)),
      Equiv.prod_comp e (fun i : J => T i),Finset.prod_coe_sort]
  rw [he,Equiv.prod_comp e (fun i : J => M i),Finset.prod_coe_sort] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
