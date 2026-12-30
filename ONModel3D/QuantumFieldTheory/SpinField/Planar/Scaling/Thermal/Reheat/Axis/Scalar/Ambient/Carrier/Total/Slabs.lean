module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Ordered.Read

/-! Sharp traces and time-separated smooth magnetic products each determine the entire future record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Rotation (Plane)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Probe (Letter Traces)
open Selection.Letter.Packet.Field.Annulus (move)
open Recovery.Plane (future)
open scoped Topology ENNReal InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2}
    (hS : IsRawField S) (hQ : Q ∈ family S) {hm : RepresentsMoments Q M}

open Equator.Rigid.Special.Axis.MagneticNet (evaluation evaluation_ae evaluation_component
  future_spin_test_zero future_test_zero independentSlab)
open Selection.Reference.LocalTest (doubled)
open scoped ENNReal InnerProductSpace

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : ENNReal.HolderTriple 4 4 2 := by
  norm_cast
  exact_mod_cast doubled 2

variable {f g : Field 2 → ℝ}

def weighted (u : Lp ℂ 2 Q.toMeasure) (hg : MemLp g 4 Q.toMeasure) :
    Lp ℝ 4 Q.toMeasure →L[ℝ] ℂ :=
  ((innerSL ℂ u).restrictScalars ℝ).comp
    ((Complex.ofRealCLM.compLpL 2 Q.toMeasure).comp
      ((ContinuousLinearMap.mul ℝ ℝ).holderL Q.toMeasure 4 4 2 (hg.toLp g)))

theorem weighted_apply (u : Lp ℂ 2 Q.toMeasure) (hg : MemLp g 4 Q.toMeasure)
    (hf : MemLp f 4 Q.toMeasure) :
    weighted u hg (hf.toLp f) =
      ∫ w, star (u w) * ((g w * f w : ℝ) : ℂ) ∂Q.toMeasure := by
  let P := (ContinuousLinearMap.mul ℝ ℝ).holder 2 (hg.toLp g) (hf.toLp f)
  change ⟪u, Complex.ofRealCLM.compLpL 2 Q.toMeasure P⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL P,
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hg.toLp g) (hf.toLp f),
    hg.coeFn_toLp, hf.coeFn_toLp] with w hw hw' hgw hfw
  change P w = _ at hw'
  rw [hw, hw', hgw, hfw, ContinuousLinearMap.mul_apply', Complex.ofRealCLM_apply,
    RCLike.inner_apply, starRingEnd_apply, mul_comm]

theorem weighted_evaluation (hm : RepresentsMoments Q M) (u : Lp ℂ 2 Q.toMeasure)
    (hg : MemLp g 4 Q.toMeasure) (f : SpinTest 2) :
    weighted u hg (evaluation hm f) =
      ∫ w, star (u w) * ((g w * w f : ℝ) : ℂ) ∂Q.toMeasure := by
  have hf := Lp.memLp (evaluation hm f)
  have he : hf.toLp _ = evaluation hm f := Lp.ext hf.coeFn_toLp
  refine (congrArg (weighted u hg) he.symm).trans ((weighted_apply u hg hf).trans ?_)
  apply integral_congr_ae
  filter_upwards [evaluation_ae hm f] with w hw
  rw [hw]

include hS hQ in
theorem future_slot (T : Traces hm)
    (u : Lp ℂ 2 Q.toMeasure) (hg : MemLp g 4 Q.toMeasure) (E : Finset ℝ)
    (hz : ∀ (i : Fin 2) (k : ℕ) (t : ℝ), 0 < t → t ∉ E → ∀ y : Plane,
      (∫ w, star (u w) * ((g w * T.read i k y (move (Pi.single 0 t) w) : ℝ) : ℂ)
        ∂Q.toMeasure) = 0)
    (f : SpinTest 2) (hc : HasCompactSupport ⇑f) (hf : tsupport ⇑f ⊆ future) :
    (∫ w, star (u w) * ((g w * w f : ℝ) : ℂ) ∂Q.toMeasure) = 0 := by
  let L := (weighted u hg).comp (evaluation hm)
  rw [← weighted_evaluation hm]
  refine future_spin_test_zero L ?_ f hc hf
  intro i b hbc hb
  let P : RealTest →L[ℝ] SpinTest 2 := SchwartzMap.postcompCLM
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
  refine future_test_zero hbc hb (L.comp P) E ?_ ?_
  · intro k t ht he y
    let X (w : Field 2) := T.read i k y (move (Pi.single 0 t) w)
    obtain ⟨ha₄,hX,hlim⟩ :=
      fourth_limit hS hQ T i k t y
    have hX₄ : MemLp X 4 Q.toMeasure := hX.mono_exponent (by norm_num)
    have ht₄ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ ha₄ X hX₄).mpr hlim
    have hl₄ := ((weighted u hg).continuous.tendsto _).comp ht₄
    rw [weighted_apply,hz i k t ht he y] at hl₄
    refine hl₄.congr' (Eventually.of_forall fun n => ?_)
    change weighted u hg ((ha₄ n).toLp _) =
      weighted u hg (evaluation hm (componentTest i (independentSlab n k t y)))
    rw [evaluation_component]
    rfl
  · intro k
    obtain ⟨C,hC,hb⟩ := fourth hS hQ T i k
    refine ⟨‖weighted u hg‖ * C.toReal,fun n t _ _ y => ?_⟩
    change ‖weighted u hg (evaluation hm (componentTest i (independentSlab n k t y)))‖ ≤ _
    refine ((weighted u hg).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [evaluation_component,Lp.norm_toLp]
    exact ENNReal.toReal_mono hC (hb n t y).2

section

open Equator.Rigid.Special.Axis.MagneticNet (mul_eight spin_product_memLp_eight complex_record_eq_zero)
open Recovery.Plane (futureSpace)

variable (T : Traces hm) (u : Lp ℂ 2 Q.toMeasure)
    (hz : ∀ (k : ℕ) (b : Fin k → Letter) (s : Fin k → ℝ),
      (∀ i, 0 < s i) → Function.Injective s →
      (∫ w, star (u w) * ((∏ i, T.read (b i).color (b i).level (b i).point.2
        (move (Pi.single 0 (s i)) w) : ℝ) : ℂ) ∂Q.toMeasure) = 0)

include hS hQ hz

private theorem vanish_mixed (m : ℕ) (f : Fin m → SpinTest 2)
    (hf : ∀ j, HasCompactSupport ⇑(f j) ∧ tsupport ⇑(f j) ⊆ future)
    (k : ℕ) (b : Fin k → Letter) (s : Fin k → ℝ)
    (hs : ∀ i, 0 < s i) (hi : Function.Injective s) :
    (∫ w, star (u w) * (((∏ j, w (f j)) *
      ∏ i, T.read (b i).color (b i).level (b i).point.2
        (move (Pi.single 0 (s i)) w) : ℝ) : ℂ) ∂Q.toMeasure) = 0 := by
  classical
  induction m generalizing k with
  | zero => simpa only [Fin.prod_univ_zero,one_mul] using hz k b s hs hi
  | succ m ih =>
    let f' (j : Fin m) := f j.succ
    have hg := mul_eight
      (spin_product_memLp_eight (Reheat.family_regularLaw hS hQ) f')
      (product_memLp_eight hS hQ T b s)
    have hslot := future_slot hS hQ T u hg (Finset.univ.image s)
    refine Eq.trans ?_ (hslot ?_ (f 0) (hf 0).1 (hf 0).2)
    · refine integral_congr_ae (.of_forall fun w => ?_)
      dsimp only
      rw [Fin.prod_univ_succ,mul_assoc,mul_comm (w (f 0))]
    intro i l t ht he y
    let c : Letter := ⟨i,l,0,y⟩
    have hpos : ∀ j : Fin (k+1), 0 < (Fin.cons t s : Fin (k+1) → ℝ) j := by
      intro j
      cases j using Fin.cases with
      | zero => exact ht
      | succ j => exact hs j
    have hin : Function.Injective (Fin.cons t s : Fin (k+1) → ℝ) := by
      apply Fin.cons_injective_of_injective _ hi
      rintro ⟨j,rfl⟩
      exact he (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    refine Eq.trans ?_ (ih f' (fun j => hf j.succ) (k+1) (Fin.cons c b) (Fin.cons t s) hpos hin)
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,c]
    rw [mul_assoc,mul_comm _ (T.read i l y (move (Pi.single 0 t) w))]

theorem powers (g : Recovery.Strong.Magnetic.Window future) (n : ℕ) :
    (∫ w, star (u w) * (((w g.val)^n : ℝ) : ℂ) ∂Q.toMeasure) = 0 := by
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fin.prod_univ_zero,mul_one] using
    vanish_mixed hS hQ T u hz n (fun _ => g.val) (fun _ => g.property)
      0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

/-- Separated sharp magnetic products are total on the entire future record. -/
theorem trace_total (hu : u ∈ futureSpace Q) : u = 0 := by
  refine complex_record_eq_zero (Reheat.family_regularLaw hS hQ)
    (mem_lpMeas_iff_aestronglyMeasurable.mp hu) (powers hS hQ T u hz)

end

open Equator.Rigid.Special.Axis.Probe (placed)
open Equator.Rigid.Special.Axis.Margin (slabTest)
open Equator.Rigid.Special.Axis.Margin.PlaneWord (placed_time_support)
open Equator.Rigid.Special.Axis.Divergence.Field (pairing_zero)
open Recovery.Plane (futureSpace)
open scoped ContDiff

def Separate {k : ℕ} (f : Fin k → RealTest) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ tsupport ⇑(f i), ∀ y ∈ tsupport ⇑(f j), x 0 ≠ y 0

theorem placed_separate {k : ℕ} {ψ : Fin k → Plane → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hc : ∀ i, HasCompactSupport (ψ i))
    {t : Fin k → ℝ} (ht : Function.Injective t) :
    ∀ᶠ n in atTop, Separate (fun i => placed (slabTest n (hψ i) (hc i)) (t i)) := by
  have hpair (i j : Fin k) : ∀ᶠ n in atTop, i ≠ j →
      ∀ x ∈ tsupport ⇑(placed (slabTest n (hψ i) (hc i)) (t i)),
      ∀ y ∈ tsupport ⇑(placed (slabTest n (hψ j) (hc j)) (t j)), x 0 ≠ y 0 := by
    by_cases hij : i = j
    · exact .of_forall fun _ h => (h hij).elim
    let ε := |t i - t j|/2
    have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr (ht.ne hij)))
    filter_upwards [placed_time_support hψ hc hε t i,placed_time_support hψ hc hε t j] with n hi hj _
    intro x hxi y hxj he
    have h₁ := hi x hxi
    have h₂ := hj y hxj
    rw [← he] at h₂
    have htri := abs_sub (x 0 - t j) (x 0 - t i)
    rw [show x 0 - t j - (x 0 - t i) = t i - t j by ring] at htri
    linarith only [show 2*ε = |t i - t j| by unfold ε; ring,h₁,h₂,htri]
  exact (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hpair i)).mono fun _ h => h

include hS hQ

theorem separate_total (T : Traces hm) {u : Lp ℂ 2 Q.toMeasure} (hu : u ∈ futureSpace Q)
    (hz : ∀ (m : ℕ) (l : Fin m → Fin 2) (f : Fin m → RealTest),
      (∀ i, HasCompactSupport ⇑(f i)) → (∀ i, tsupport ⇑(f i) ⊆ future) →
      Separate f →
      (∫ w, star (u w) * ((∏ i, w (componentTest (l i) (f i)) : ℝ) : ℂ) ∂Q.toMeasure) = 0) :
    u = 0 := by
  refine trace_total hS hQ T u (fun k b s hs hi => ?_) hu
  obtain ⟨R,hR⟩ := Surface.Lift.placed_square_bound hS hQ hm (fun i => (b i).color) s
    (fun i => (b i).plane_smooth) (fun i => (b i).plane_compact) (fun i => (b i).plane_nonneg)
    (Y := fun i => T.vector 0 (b i).level (b i).point.2) (fun i => T.reference _ _)
  refine pairing_zero (Lp.memLp u).star (fun n i => (continuous_eval_const _).aestronglyMeasurable)
    (fun i => Surface.Lift.placed_inMeasure hS hQ hm (b i).color (s i)
      (T.limit (b i).color (b i).level (b i).point.2) (T.real (b i).color (b i).level (b i).point.2))
    (product_memLp hS hQ T b s) hR ?_
  have hsep := placed_separate (fun i => (b i).plane_smooth)
    (fun i => (b i).plane_compact) hi
  have hfut (i) := Margin.PlaneWord.placed_time_support (fun i => (b i).plane_smooth)
    (fun i => (b i).plane_compact) (hs i) s i
  filter_upwards [hsep,eventually_all.mpr hfut] with n h₁ h₂
  refine hz k (fun i => (b i).color) _
    (fun i => Margin.PlaneWord.placed_compact (fun i => (b i).plane_smooth) (fun i => (b i).plane_compact) n s i)
    (fun i x hx => ?_) h₁
  have h₃ := (abs_lt.mp (h₂ i x hx)).1
  exact show 0 < x 0 by linarith only [h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total
end
