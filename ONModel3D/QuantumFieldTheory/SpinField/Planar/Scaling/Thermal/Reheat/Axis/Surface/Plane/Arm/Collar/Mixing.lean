module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Mixing.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Forecast.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Mixing
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Entropy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Exterior.Observation

/-! One finite label, readable outside the second window and converging on the field, controls the redraw defect on the nested thermal mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Scaling.Equator Scaling.Equator.Contact.Outer
open Scaling.Equator.Loop.Time.Light (Index Patch mesh)
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits)
open Multiply (alignedPose)
open Equator.Plane (block layer data block_mono)
open Equator.Plane.Bridge (Config)
open Recovery.Plane.Contact (planePosition)
open Recovery.Strong.Mesh (field)
open NonGaussian (betaChi)
open scoped Topology

theorem mixing {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Surface.Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Opening.Expands r)
    (hcorner : Guard.Corner) (hsc : Opening.Buffer.Screens)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {X Y : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXY : Disjoint (closure X) (closure Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (u : I → ℕ → Recovery.Plane.Hole.Reading),
      (∀ j, u j ∈ Recovery.Plane.Arm.side ρ π G a U Y) ∧
      ∀ᶠ p in mesh U, ∃ f : Law.Words p → I,
        (∀ w v, rest (Law.bits a Y p) w = rest (Law.bits a Y p) v → f w = f v) ∧
        (∀ j w, (u j p.1).wave p w = if f w = j then 1 else 0) ∧
        defect (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits_le a Y p) f ≤ ε := by
  obtain ⟨P,hoP,hP,hXP,hPY,hAB,I,finite,dec,k,f,u,hu',hside,hscore⟩ :=
    score r hS h ht he hi hcorner hu hoX hbX hXY (ε := ε/16) (by positivity)
  refine ⟨I,finite,dec,u,hside,?_⟩
  rw [Loop.Time.Light.eventually_mesh]
  obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp hbX
  filter_upwards [hscore.filter_mono hu,
    (tail_bounded h hsc (max K 0) (show 0 < (ε/16)^2 by positivity)).filter_mono hu] with i hs htail
  have hA' := htail (sites t alignedPose X i) fun j hj => by
    rw [← div_eq_mul_inv]
    exact Recovery.Plane.Arm.Collar.place_bounded (a i) j (le_max_right K 0)
      ((hK _ ((Scaling.Recovery.Plane.Arm.Exhaust.mem_aligned he
        ⟨hoX.measurableSet,hbX⟩ i j).mp hj)).trans (le_max_left K 0))
  filter_upwards [box (β i) (hAB i) (f i) (by positivity : 0 < ε/16) hA' hs] with n hn
  filter_upwards [hn.2,eventually_ge_atTop (k i)] with m hm hkm
  let p : Index := (i,n,m)
  let A := sites t alignedPose X i
  let B := sites t alignedPose P i
  have hB : block m B ⊆ block m (layer n) := block_mono le_rfl hn.1
  have hT : block m A ⊆ block m B := block_mono le_rfl (hAB i)
  have hA : block m A = Law.bits a X p :=
    Recovery.Plane.Arm.Collar.bits_aligned he ⟨hoX.measurableSet,hbX⟩ p ((hAB i).trans hn.1)
  have hd : Disjoint (block m B) (Law.bits a Y p) := by
    rw [show block m B = Law.bits a P p from Recovery.Plane.Arm.Collar.bits_aligned he hP p hn.1]
    exact Law.bits_disjoint a P Y p hPY
  let g := label hB hT (Multiply.Digit.lift hkm (f i))
  refine ⟨g,fun w v h => label_eq hB hT _ (Recovery.Plane.Hole.Assembly.restrict_eq hB hd.symm h),fun j w => ?_,?_⟩
  · have hs' : (u j i).s ⊆ Patch.total p := by
      rw [hu' j i]
      exact block_mono hkm hn.1
    change (u j i).wave p w = _
    rw [Recovery.Plane.Hole.Reading.wave,dite_eq_left hs']
    have huf := hu' j i
    revert hs'
    rw [huf]
    intro hs'
    rfl
  · have h := hm hkm hB (Law.bits a Y p) (Law.bits_le a Y p) hd
    rw [Recovery.Plane.Arm.Collar.defect_congr _ hA _ (Law.bits_le a X p)] at h
    exact h.trans (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
