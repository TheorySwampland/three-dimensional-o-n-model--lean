module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Score.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Exterior.Observation
import Mathlib.Tactic.Linarith

/-! On the original infinite Gibbs law, a single finite label on an
enlarged region controls the redraw while its indicators converge on the
common magnetic realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Scaling Scaling.Equator Scaling.Equator.Contact.Outer
open Multiply (alignedPose alignedPose_cell)
open Plane (block layer)
open Plane.Bridge (Config)
open Recovery.Block.Distance (sample)
open Recovery.Plane.Contact (planePosition)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Strong.Mesh (field)
open Entry.Reveal (seen)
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
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {X Y : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXY : Disjoint (closure X) (closure Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Set ℂ, IsOpen P ∧ Sweep.Window P ∧ closure X ⊆ P ∧ Disjoint P Y ∧
      let A := sites t alignedPose X
      let B := sites t alignedPose P
      ∃ (hAB : ∀ i, A i ⊆ B i) (I : Type) (finite : Fintype I) (dec : DecidableEq I),
        letI := finite
        letI := dec
        ∃ (k : ℕ → ℕ) (f : ∀ i, Entry.Head (A i) (B i) (k i) → I)
          (u : I → ℕ → Hole.Reading),
          (∀ j i, u j i = indicator (hAB i) (f i) j) ∧
          (∀ j, u j ∈ Arm.side ρ π G a U Y) ∧
          ∀ᶠ i in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ hkm : k i ≤ m,
            Entry.left ν.toMeasure (Entry.head (A i) (B i) m)
              (Entry.observe (block m (layer n) \ block m (B i)))
              (Label.tag (Multiply.Digit.lift hkm (f i))) ≤ ε := by
  obtain ⟨P,Q,hoP,hP,hXP,_,_,hPQ,hQY,J,hJ⟩ :=
    Multiply.aligned_transport r hν hS ha hlim hμ he hi hoX hbX hXY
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
    Entry.exterior_estimate hν hS ha hlim hμ hη hη' ht he alignedPose alignedPose_cell
      ⟨hoX.measurableSet,hbX⟩ hP hoP hXP hAB
  let v (i : ℕ) (σ : Config) := (sample S z a b j i σ,sample S z a c k i σ)
  obtain ⟨N,L,T,hL,hT,hlimT,herr⟩ :=
    Entry.score r.mesh r.field hJ (Entry.represented_of_realization hS hlim r J)
      ((Recovery.Cell.measurable_read b j).prodMk (Recovery.Cell.measurable_read c k))
      (fun i => (Recovery.Block.Distance.measurable hS z a b j i).prodMk
        (Recovery.Block.Distance.measurable hS z a c k i)) (Entry.mark_sample r hb hc j k) hη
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
      plane_limit r.field (r.plane hν hS ha hlim hμ) hFm (fun _ σ => hunit _) hgm
        (fun _ => hunit _) (hlimT l)
    have ht' := combine_limits
      (F := fun i ξ => (u l i).value (π i ξ)) (H := fun i => F i ∘ π i)
      (fun i => by
        simp_rw [u,indicator_value]
        exact ((measurable_of_countable (flag l ∘ f i)).comp (Entry.measurable_head _ _ _)).comp
          (r.mesh i).measurable)
      (fun i ξ => by
        simp only [u,indicator_value]
        exact hunit _)
      hs (hcurve l)
    refine ⟨.of_forall fun i q hq => ?_,g₀,hm,hb₀,ht'.mono_left hu⟩
    have hmem : q.1 ∈ B i := (Plane.mem_block.mp hq).1
    exact Set.disjoint_left.mp hPY ((Scaling.Recovery.Plane.Arm.Exhaust.mem_aligned he hP i q.1).mp hmem)
  · filter_upwards [hcost,hest] with i hcost_i hest_i
    exact (fixed_digits hν (hAB i) hη hest_i hcost_i).mono fun n hn =>
      hn.mono fun m hm hkm => (hm hkm).trans hε'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
