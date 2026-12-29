module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Mixing.Box
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Exterior.Observation

/-! For every accuracy a single finite label, magnetic in the limit and
readable outside the second window, makes the two sides of every large
box conditionally independent up to that accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Scaling Scaling.Equator Scaling.Equator.Contact.Outer
open Scaling.Equator.Loop.Time.Light (Index Patch mesh)
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits)
open Multiply (alignedPose)
open Plane (block layer data block_mono)
open Plane.Bridge (Config)
open Recovery.Plane.Contact (planePosition)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Strong.Mesh (field)
open NonGaussian (betaChi)
open scoped Topology

private theorem defect_congr {α I : Type} [DecidableEq α] [DecidableEq I] {D X X' Y : Finset α}
    (μ : ProbabilityMeasure (α → Bool)) (h : X = X') (hX : X ⊆ D) (hX' : X' ⊆ D) (hY : Y ⊆ D)
    (f : UniqueCFT.Entropy.Pattern D → I) : defect μ hX hY f = defect μ hX' hY f := by
  subst h
  rfl

private theorem bits_aligned {t : ℕ → ℝ} {a : ℕ → Spacing}
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) {X : Set ℂ} (hX : Sweep.Window X) (p : Index)
    (h : sites t alignedPose X p.1 ⊆ layer p.2.1) :
    block p.2.2 (sites t alignedPose X p.1) = Law.bits a X p := by
  ext b
  rw [Plane.mem_block, Law.mem_bits, Patch.total, Plane.mem_block,
    Scaling.Recovery.Plane.Arm.Exhaust.mem_aligned he hX]
  constructor
  · rintro ⟨hx,hb⟩
    exact ⟨⟨h ((Scaling.Recovery.Plane.Arm.Exhaust.mem_aligned he hX _ _).mpr hx),hb⟩,hx⟩
  · rintro ⟨⟨_,hb⟩,hx⟩
    exact ⟨hx,hb⟩

theorem mixing {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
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
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (u : I → ℕ → Hole.Reading),
      (∀ j, u j ∈ Arm.side ρ π G a U Y) ∧
      ∀ᶠ p in mesh U, ∃ f : Law.Words p → I,
        (∀ w v, rest (Law.bits a Y p) w = rest (Law.bits a Y p) v → f w = f v) ∧
        (∀ j w, (u j p.1).wave p w = if f w = j then 1 else 0) ∧
        defect (data (Plane.sample p.2.1)) (Law.bits_le a X p) (Law.bits_le a Y p) f ≤ ε := by
  obtain ⟨P,hoP,hP,hXP,hPY,hAB,I,finite,dec,k,f,u,hu',hside,hscore⟩ :=
    score r hν hS ha hlim hμ ht he hi hu hoX hbX hXY (ε := ε/16) (by positivity)
  refine ⟨I,finite,dec,u,hside,?_⟩
  rw [Loop.Time.Light.eventually_mesh]
  filter_upwards [hscore.filter_mono hu] with i hs
  filter_upwards [box hν (hAB i) (f i) (by positivity : 0 < ε/16) hs] with n hn
  filter_upwards [hn.2,eventually_ge_atTop (k i)] with m hm hkm
  let p : Index := (i,n,m)
  let A := sites t alignedPose X i
  let B := sites t alignedPose P i
  have hB : block m B ⊆ block m (layer n) := block_mono le_rfl hn.1
  have hT : block m A ⊆ block m B := block_mono le_rfl (hAB i)
  have hA : block m A = Law.bits a X p :=
    bits_aligned he ⟨hoX.measurableSet,hbX⟩ p ((hAB i).trans hn.1)
  have hd : Disjoint (block m B) (Law.bits a Y p) := by
    rw [show block m B = Law.bits a P p from bits_aligned he hP p hn.1]
    exact Law.bits_disjoint a P Y p hPY
  let g := label hB hT (Multiply.Digit.lift hkm (f i))
  refine ⟨g,fun w v h => label_eq hB hT _ (Hole.Assembly.restrict_eq hB hd.symm h),fun j w => ?_,?_⟩
  · have hs' : (u j i).s ⊆ Patch.total p := by
      rw [hu' j i]
      exact block_mono hkm hn.1
    change (u j i).wave p w = _
    rw [Hole.Reading.wave,dite_eq_left hs']
    have huf := hu' j i
    revert hs'
    rw [huf]
    intro hs'
    rfl
  · have h := hm hkm hB (Law.bits a Y p) (Law.bits_le a Y p) hd
    rw [defect_congr _ hA _ (Law.bits_le a X p)] at h
    exact h.trans (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
