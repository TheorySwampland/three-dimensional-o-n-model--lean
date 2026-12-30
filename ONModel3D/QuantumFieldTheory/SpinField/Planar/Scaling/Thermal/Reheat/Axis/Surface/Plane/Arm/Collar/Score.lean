module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Score.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Represented
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Exterior.Observation
import Mathlib.Tactic.Linarith

/-! One finite label controls the redraw on each thermal row. Its indicators converge on the common magnetic representation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Scaling.Equator Scaling.Equator.Contact.Outer
open Multiply (alignedPose alignedPose_cell)
open Equator.Plane (block layer)
open Equator.Plane.Bridge (Config)
open StatisticalMechanics.PhaseDiagram
open Recovery.Plane.Contact (planePosition)
open Recovery.Strong.Mesh (field)
open Equator.Contact.Outer.Entry.Reveal (seen)
open Redraw (flag)
open NonGaussian (betaChi)
open scoped Topology

private theorem flag_measurable {α K : Type*} {m : MeasurableSpace α} [Countable K]
    [DecidableEq K] {T : α → K} (h : ∀ j, MeasurableSet[m] (T ⁻¹' {j})) (l : K) :
    Measurable[m] fun x => flag l (T x) := by
  let _ : MeasurableSpace K := ⊤
  exact (measurable_of_countable (flag l)).comp (measurable_to_countable' h)

set_option maxHeartbeats 650000 in
theorem score {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Surface.Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Opening.Expands r)
    (hcorner : Guard.Corner)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {X Y : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXY : Disjoint (closure X) (closure Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Set ℂ, IsOpen P ∧ Sweep.Window P ∧ closure X ⊆ P ∧ Disjoint P Y ∧
      let A := sites t alignedPose X
      let B := sites t alignedPose P
      ∃ (hAB : ∀ i, A i ⊆ B i) (I : Type) (finite : Fintype I) (dec : DecidableEq I),
        letI := finite
        letI := dec
        ∃ (k : ℕ → ℕ) (f : ∀ i, Equator.Contact.Outer.Entry.Head (A i) (B i) (k i) → I)
          (u : I → ℕ → Recovery.Plane.Hole.Reading),
          (∀ j i, u j i = indicator (hAB i) (f i) j) ∧
          (∀ j, u j ∈ Recovery.Plane.Arm.side ρ π G a U Y) ∧
          ∀ᶠ i in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ hkm : k i ≤ m,
            Equator.Contact.Outer.Entry.left (XY.freeState (β i)).toMeasure (Equator.Contact.Outer.Entry.head (A i) (B i) m)
              (Equator.Contact.Outer.Entry.observe (block m (layer n) \ block m (B i)))
              (Label.tag (Multiply.Digit.lift hkm (f i))) ≤ ε := by
  obtain ⟨P,Q,hoP,hP,hXP,_,_,hPQ,hQY,J,hJ⟩ :=
    Collar.Entry.aligned_transport r hS h he hi hcorner hoX hbX hXY
  let _ := instMeasurableSpaceField 2
  have hPY : Disjoint P Y := hQY.mono_left (subset_closure.trans hPQ)
  let A := sites t alignedPose X
  let B := sites t alignedPose P
  have hAB : ∀ i, A i ⊆ B i := sites_mono hP (subset_closure.trans hXP) t alignedPose
  let η := min (ε/12) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hη' : η ≤ 1 := min_le_right _ _
  have hε' : 12 * η ≤ ε := by linarith only [show η ≤ ε/12 from min_le_left _ _]
  obtain ⟨D,E,b,c,j,k,hb,hc,hest⟩ :=
    Collar.Entry.exterior_estimate hS h hη hη' ht he alignedPose alignedPose_cell
      ⟨hoX.measurableSet,hbX⟩ hP hoP hXP hAB
  let v (i : ℕ) (σ : Config) := (Opening.Block.Distance.sample S z a b j i σ,Opening.Block.Distance.sample S z a c k i σ)
  obtain ⟨N,L,T,hL,hT,hlimT,herr⟩ :=
    Collar.Entry.score r.mesh r.field hJ (Collar.Entry.represented_of_realization r hS h J)
      ((Recovery.Cell.measurable_read b j).prodMk (Recovery.Cell.measurable_read c k))
      (fun i => (Opening.Block.Distance.measurable hS z a b j i).prodMk
        (Opening.Block.Distance.measurable hS z a c k i)) (Collar.Entry.mark_sample r hb hc j k) hη
  obtain ⟨depth,f,hcurve,hcost⟩ := choose_digits (b := v) r.mesh hAB hT hη herr
  let u q i := indicator (hAB i) (f i) q
  refine ⟨P,hoP,hP,hXP,hPY,hAB,_,inferInstance,inferInstance,depth,f,u,fun _ _ => rfl,?_,?_⟩
  · intro l
    let F (i : ℕ) (σ : Config) := flag l (T i σ)
    let g (φ : Field 2) := flag l (L φ)
    have hFm (i : ℕ) : Measurable[Recovery.Plane.face] (F i) :=
      (flag_measurable (hT i) l).mono (seen_face _) le_rfl
    have hgm : Measurable g := flag_measurable hL l
    have hunit (q) : 0 ≤ flag l q ∧ flag l q ≤ 1 := by
      unfold flag
      split <;> norm_num
    obtain ⟨g₀,hm,hb₀,hs⟩ :=
      plane_limit r.field (Opening.plane r hS h hcorner) hFm (fun _ σ => hunit _) hgm
        (fun _ => hunit _) (hlimT l)
    have ht' := combine_limits
      (F := fun i ξ => (u l i).value (π i ξ)) (H := fun i => F i ∘ π i)
      (fun i => by
        simp_rw [u,indicator_value]
        exact ((measurable_of_countable (flag l ∘ f i)).comp (Equator.Contact.Outer.Entry.measurable_head _ _ _)).comp
          (r.mesh i).measurable)
      (fun i ξ => by
        simp only [u,indicator_value]
        exact hunit _)
      hs (hcurve l)
    refine ⟨.of_forall fun i q hq => ?_,g₀,hm,hb₀,ht'.mono_left hu⟩
    have hmem : q.1 ∈ B i := (Equator.Plane.mem_block.mp hq).1
    exact Set.disjoint_left.mp hPY ((Scaling.Recovery.Plane.Arm.Exhaust.mem_aligned he hP i q.1).mp hmem)
  · filter_upwards [hcost,hest] with i hcost_i hest_i
    exact (fixed_digits (β i) (hAB i) hη hest_i hcost_i).mono fun n hn =>
      hn.mono fun m hm hkm => (hm hkm).trans hε'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
