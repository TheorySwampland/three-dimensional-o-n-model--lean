module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Account
import Mathlib.Tactic.Positivity

/-! A paid part of the original physical gap at every radius. On
two disjoint regions the scalar charges add exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open MeasureTheory Metric Set
open Atlas (area)
open Atlas.Gap (cover cover_measurable)
open QFTInfra.Foundation (radius)
variable {g : Graph} {z w : Atlas.Space} {K C B D R s r : ℝ}
    {U V : Set Atlas.Space}

abbrev Section := ℝ → Set Atlas.Space

def flow (A : Section) (r : ℝ) := area.real (A r) / r^4

def paid (A : Section) (s : ℝ) := ∫ r in Ioc 0 s, flow A r

structure Valid (A : Section) : Prop where
  measurable : ∀ r, MeasurableSet (A r)
  integrable : ∀ s, IntegrableOn (flow A) (Ioc 0 s)

def Split (A B : Section) := ∀ r, Disjoint (A r) (B r)

variable {A T : Section}

theorem valid_bot : Valid ⊥ where
  measurable := fun _ => MeasurableSet.empty
  integrable s := by
    have he : flow ⊥ = fun _ => 0 := by
      funext x
      change area.real ∅ / x^4 = 0
      rw [measureReal_empty,zero_div]
    rw [he]
    exact integrableOn_zero

theorem paid_bot (s : ℝ) : paid ⊥ s = 0 := by
  change (∫ x in Ioc 0 s, area.real ∅ / x^4) = _
  simp

theorem paid_nonneg (A : Section) (s : ℝ) : 0 ≤ paid A s :=
  integral_nonneg fun _ => div_nonneg measureReal_nonneg (by positivity)

theorem Valid.add_flow (ht : Valid T) (hd : Split A T) :
    flow (A ⊔ T) = fun r => flow A r + flow T r := by
  funext r
  change area.real (A r ∪ T r) / r^4 = _
  rw [measureReal_union (hd r) (ht.measurable r),add_div]
  rfl

theorem Valid.join (h : Valid A) (ht : Valid T) (hd : Split A T) : Valid (A ⊔ T) where
  measurable r := (h.measurable r).union (ht.measurable r)
  integrable s := by
    rw [ht.add_flow hd]
    exact (h.integrable s).add (ht.integrable s)

theorem Valid.paid_sup (h : Valid A) (ht : Valid T) (hd : Split A T) (s : ℝ) :
    paid (A ⊔ T) s = paid A s + paid T s := by
  rw [paid,ht.add_flow hd,integral_add (h.integrable s) (ht.integrable s)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Cut a physical region at the aperture radius. The difference from
the disjoint descendant sections has precisely the unpaid charge. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open MeasureTheory Metric Set
open Atlas (area)
open Atlas.Gap (cover cover_measurable)
open QFTInfra.Foundation (radius)
variable {g : Graph} {z w : Atlas.Space} {K C B D R s r : ℝ}
    {U V : Set Atlas.Space}

variable {A T : Section}

def clip (g : Graph) (U : Set Atlas.Space) (R : ℝ) : Section :=
  fun r => if r ≤ R then U ∩ cover g.point g.initialScale r else ∅

theorem valid_clip (g : Graph) (hU : MeasurableSet U) (R : ℝ) :
    Valid (clip g U R) where
  measurable r := by
    unfold clip
    split
    · exact hU.inter (cover_measurable ..)
    exact MeasurableSet.empty
  integrable s := by
    have h : flow (clip g U R) = (Iic R).indicator (slice g U) := by
      funext r
      by_cases hr : r ≤ R
      · rw [indicator_of_mem (Set.mem_Iic.mpr hr),flow,clip,ite_eq_left hr]
        rfl
      rw [indicator_of_notMem (mt Set.mem_Iic.mp hr),flow,clip,ite_eq_right hr,
        measureReal_empty,zero_div]
    rw [h]
    exact (Terminal.integrable g U s).indicator measurableSet_Iic

def Unspent (A T : Section) : Section := fun r => A r \ T r

theorem Valid.difference (ht : Valid T) (h : T ≤ A) :
    flow (Unspent A T) = fun r => flow A r - flow T r := by
  funext r
  rw [flow,Unspent,measureReal_sdiff (h r) (ht.measurable r),sub_div]
  rfl

theorem Valid.unspent (ha : Valid A) (ht : Valid T) (h : T ≤ A) : Valid (Unspent A T) where
  measurable r := (ha.measurable r).diff (ht.measurable r)
  integrable s := by
    rw [ht.difference h]
    exact (ha.integrable s).sub (ht.integrable s)

theorem Valid.deduct (ha : Valid A) (ht : Valid T) (h : T ≤ A) (s : ℝ) :
    paid (Unspent A T) s = paid A s - paid T s := by
  rw [paid,ht.difference h,integral_sub (ha.integrable s) (ht.integrable s)]
  rfl

theorem Valid.mono (ha : Valid A) (hr : r ≤ s) :
    paid A r ≤ paid A s :=
  setIntegral_mono_set (ha.integrable s)
    (.of_forall fun _ => div_nonneg measureReal_nonneg (by positivity))
    (.of_forall (Ioc_subset_Ioc_right hr))

def Covered (g : Graph) (A : Section) := ∀ r, A r ⊆ cover g.point g.initialScale r

theorem Covered.bound (ha : Covered g A) (h : Valid A) (s : ℝ) : paid A s ≤ g.gap s :=
  integral_mono (h.integrable s) (Atlas.Gap.integrable g.initial_pos g.point s)
    fun r => div_le_div_of_nonneg_right (measureReal_mono (ha r)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
