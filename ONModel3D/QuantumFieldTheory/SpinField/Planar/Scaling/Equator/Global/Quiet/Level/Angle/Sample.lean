module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Ordered.Power

/-! An ordered Euclidean product on the magnetic law. Its reading lies in
the future record. The shift of a tail is the pullback of its reading by
the time translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory NonGaussian Set
open QFTInfra.Foundation
open FirstZero (RegularLaw)
open UniqueCFT (OrderedTest)
open UniqueCFT.GNS.Spectrum.Wick (shiftWord)
open Rigid.Special.Axis.MagneticNet (spin_product_memLp_eight)
open Rigid.Special.Axis.Margin.Sequence (timePull timePull_apply)
open Recovery.Plane (future futureSpace stationary)
open Recovery.Strong.Magnetic (info evaluate)
open Selection.Letter.Packet.Field.Annulus renaming move → sampleMove
open scoped Topology

variable {m : ℕ} {Q : FieldLaw 2} (hQ : RegularLaw Q) (l : Fin m → Fin 2) (u : OrderedTest m)

/-- Evaluate the scalar tests in the chart of the law. -/
def wordValue (w : Field 2) : ℝ := ∏ i, w (componentTest (l i) (swapTest (u.f i)))

include hQ in
theorem wordValue_four : MemLp (wordValue l u) 4 Q.toMeasure :=
  (spin_product_memLp_eight hQ (fun i => componentTest (l i) (swapTest (u.f i)))).mono_exponent (by norm_num)

theorem wordValue_measurable : Measurable[info future] (wordValue l u) := by
  refine Finset.measurable_prod _ fun i _ => ?_
  let f := swapTest (u.f i)
  have ht : tsupport ⇑(componentTest (N := 2) (l i) f) ⊆ tsupport ⇑f :=
    tsupport_comp_subset (g := fun t : ℝ => t • EuclideanSpace.single (l i) (1 : ℝ)) (zero_smul _ _) f
  refine evaluate ((swapTest_compact (u.compact i)).of_isClosed_subset (isClosed_tsupport _) ht)
    (ht.trans fun x hx => ?_)
  have h := u.positive i (swapPoint x) (by rwa [← Set.mem_preimage,← swapTest_support])
  rwa [swapPoint_zero] at h

include hQ in
theorem wordValue_two : MemLp (fun w => (wordValue l u w : ℂ)) 2 Q.toMeasure :=
  Complex.ofRealCLM.comp_memLp' ((wordValue_four hQ l u).mono_exponent (by norm_num))

def sampleWord : Lp ℂ 2 Q.toMeasure := (wordValue_two hQ l u).toLp _

theorem sampleWord_ae :
    ⇑(sampleWord hQ l u) =ᵐ[Q.toMeasure] fun w => (wordValue l u w : ℂ) :=
  (wordValue_two hQ l u).coeFn_toLp

theorem sampleWord_future : sampleWord hQ l u ∈ futureSpace Q :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((Complex.continuous_ofReal.measurable.comp
      (wordValue_measurable l u)).aestronglyMeasurable.congr (sampleWord_ae hQ l u).symm)

theorem wordValue_shift {s : ℝ} (hs : 0 ≤ s) (w : Field 2) :
    wordValue l (shiftWord hs u) w = wordValue l u (sampleMove (Pi.single 0 s) w) :=
  Finset.prod_congr rfl fun i _ => swapTest_shift (l i) (u.f i) s w

theorem sampleWord_shift {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    {s : ℝ} (hs : 0 ≤ s) :
    ⇑(timePull hν hS ha hl s (sampleWord hQ l u)) =ᵐ[Q.toMeasure] fun w =>
      (wordValue l (shiftWord hs u) w : ℂ) := by
  refine (timePull_apply hν hS ha hl s _).trans
    (((stationary hν hS ha hl _).quasiMeasurePreserving.ae_eq_comp (sampleWord_ae hQ l u)).trans ?_)
  exact .of_forall fun w => congrArg Complex.ofReal (wordValue_shift l u hs w).symm

theorem sampleWord_succ (k : Fin (m+1) → Fin 2) (v : OrderedTest (m+1)) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i, v.f i.succ = (shiftWord hs u).f i) :
    ⇑(sampleWord hQ k v) =ᵐ[Q.toMeasure] fun w =>
      ((wordValue (Fin.tail k) (shiftWord hs u) w * w (componentTest (k 0) (swapTest (v.f 0))) : ℝ) : ℂ) := by
  refine (sampleWord_ae hQ k v).trans (.of_forall fun w => ?_)
  refine congrArg Complex.ofReal ?_
  rw [wordValue,Fin.prod_univ_succ,mul_comm]
  simp only [h,wordValue,Fin.tail]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
