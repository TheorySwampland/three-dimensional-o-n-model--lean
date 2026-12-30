module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Dense
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Order
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Order

/-! Approximate magnetic readings by ordered thermal traces near their support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Phase

section

open Critical Filter MeasureTheory QFTInfra.Foundation
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (slabTime slabTest)
open scoped Topology ContDiff InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

open NonGaussian
open Critical.Rotation (Plane)
open Equator.Rigid.Special.Axis.MagneticNet
open Equator.Rigid.Special.Axis.Probe (Traces)
open Equator.Rigid.Special.Axis.Divergence.Slice (spot reading reading_ae)
open scoped ENNReal

variable (hS : IsRawField S) (hQ : Q ∈ family S)

open Equator.Rigid.Special.Axis.Divergence.Slice (lift separate local_zero)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : ENNReal.HolderTriple 4 4 2 := by
  norm_cast
  exact_mod_cast Selection.Reference.LocalTest.doubled 2

/-- The sharp-time trace of the bump of level k at the point x. -/
def placed {hm : RepresentsMoments Q M} (T : Traces hm) (i : Fin 2) (k : ℕ) (x : Point 2) :
    Lp ℂ 2 Q.toMeasure := forward hS hQ (x 0) (T.vector i k (spot x)).val

private theorem reading_slab (hm : RepresentsMoments Q M) (i : Fin 2) (n k : ℕ) (x : Point 2) :
    reading hm (componentTest i (independentSlab n k (x 0) (spot x))) =
      forward hS hQ (x 0) (Margin.Color.fieldLeg hm i
        (slabTest n (Transfer.chartSmooth k (spot x)) (Transfer.chartCompact k (spot x)))) := by
  apply Lp.ext
  have hs := (Surface.stationary hS hQ (Pi.single 0 (x 0))).quasiMeasurePreserving
  filter_upwards [reading_ae hm (componentTest i (independentSlab n k (x 0) (spot x))),
    forward_ae hS hQ (x 0) (Margin.Color.fieldLeg hm i
      (slabTest n (Transfer.chartSmooth k (spot x)) (Transfer.chartCompact k (spot x)))),
    hs.ae_eq_comp (Margin.Color.fieldLeg_apply hm i
      (slabTest n (Transfer.chartSmooth k (spot x)) (Transfer.chartCompact k (spot x))))] with w h₁ h₂ h₃
  rw [h₁,h₂]
  refine Eq.trans ?_ h₃.symm
  exact congrArg Complex.ofReal (Probe.placed_apply i _ (x 0) w)

/-- The traces near the support of a test. -/
def Near {hm : RepresentsMoments Q M} (T : Traces hm) (k₀ : ℕ) (f : SpinTest 2) :
    Set (Lp ℂ 2 Q.toMeasure) :=
  {v | ∃ (i : Fin 2) (k : ℕ) (x : Point 2), k₀ ≤ k ∧ x ∈ tsupport ⇑f ∧ v = placed hS hQ T i k x}

theorem dense {hm : RepresentsMoments Q M}
    (T : Traces hm) (k₀ : ℕ) {f : SpinTest 2} (hf : HasCompactSupport ⇑f) :
    reading hm f ∈ closure (Submodule.span ℝ (Near hS hQ T k₀ f) : Set (Lp ℂ 2 Q.toMeasure)) := by
  by_contra hx
  obtain ⟨l,hz,hne⟩ := separate _ hx
  let L : SpinTest 2 →L[ℝ] ℂ := Complex.ofRealCLM.comp (l.comp (reading hm))
  refine hne (Complex.ofReal_injective ((show L f = 0 from ?_).trans Complex.ofReal_zero.symm))
  refine local_zero L k₀ hf (fun i k hk x hx => ?_) fun i k hk => ?_
  · let P := forward hS hQ (x 0)
    have ht := (P.continuous.tendsto _).comp (T.limit i k (spot x))
    have hl' := (Complex.continuous_ofReal.tendsto _).comp ((l.continuous.tendsto _).comp ht)
    rw [show l (P (T.vector i k (spot x)).val) = 0 from
      hz _ (Submodule.subset_span ⟨i,k,x,hk,hx,rfl⟩),Complex.ofReal_zero] at hl'
    refine hl'.congr fun n => ?_
    change _ = ((l (reading hm _) : ℝ) : ℂ)
    rw [reading_slab hS hQ]
    rfl
  · obtain ⟨C,hC,hb⟩ := Total.fourth hS hQ T i k
    let R : Lp ℝ 4 Q.toMeasure →L[ℝ] ℂ := Complex.ofRealCLM.comp (l.comp (lift Q))
    refine ⟨‖R‖ * C.toReal,fun n x _ => ?_⟩
    change ‖R (evaluation hm (componentTest i (independentSlab n k (x 0) (spot x))))‖ ≤ _
    refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [evaluation_component,Lp.norm_toLp]
    exact ENNReal.toReal_mono hC (hb n (x 0) (spot x)).2

end

section

open Critical Filter MeasureTheory QFTInfra.Foundation
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (slabTime slabTest)
open scoped Topology ContDiff InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

open NonGaussian
open Critical.Rotation (Plane)
open Equator.Rigid.Special.Axis.MagneticNet
open Equator.Rigid.Special.Axis.Probe (Traces)
open Equator.Rigid.Special.Axis.Divergence.Slice (spot reading reading_ae)
open scoped ENNReal

variable (hS : IsRawField S) (hQ : Q ∈ family S)

open Equator.Rigid.Special.Axis.Divergence.Slice (apart)

private theorem pull_near (s : ℝ) (v : Recovery.Plane.space Q) :
    Tendsto (fun u : ℝ => forward hS hQ (s+u) v.val) (𝓝[>] 0) (𝓝 (forward hS hQ s v.val)) := by
  have h : Continuous (fun u : ℝ => forward hS hQ (s+u) v.val) :=
    (continuous_forward hS hQ v.val).comp (continuous_const.add continuous_id)
  simpa only [add_zero] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))

theorem ordered {M : MomentFamily 2}
    {hm : RepresentsMoments Q M} (T : Traces hm) (k₀ : ℕ) {f : SpinTest 2}
    (hf : HasCompactSupport ⇑f) {O : Set (Point 2)} (ho : IsOpen O) (hO : tsupport ⇑f ⊆ O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (i : Fin m → Fin 2) (k : Fin m → ℕ) (x : Fin m → Point 2) (c : Fin m → ℝ),
      (∀ j, k₀ ≤ k j ∧ x j ∈ O) ∧ StrictMono (fun j => x j 0) ∧
      ‖reading hm f - ∑ j, c j • placed hS hQ T (i j) (k j) (x j)‖ < ε := by
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp (dense hS hQ T k₀ hf) (ε/2) (half_pos hε)
  obtain ⟨m,c,g,rfl⟩ := Submodule.mem_span_set'.mp hw
  have hg (j : Fin m) : ∃ (i : Fin 2) (k : ℕ) (x : Point 2), k₀ ≤ k ∧ x ∈ tsupport ⇑f ∧
      (g j).val = placed hS hQ T i k x := (g j).property
  choose i k x hk hx hg using hg
  let y (d : ℝ) (j : Fin m) : Point 2 := x j + Pi.single 0 (d*((j:ℝ)+1))
  have hy₀ (d : ℝ) (j : Fin m) : y d j 0 = x j 0 + d*((j:ℝ)+1) := by simp [y]
  have hspot (d : ℝ) (j : Fin m) : spot (y d j) = spot (x j) := by
    have hh : (Reading.event (y d j)).2 = (Reading.event (x j)).2 := by
      ext l
      change (x j + Pi.single 0 (d*((j:ℝ)+1)) : Point 2) l.succ = x j l.succ
      simp
    rw [spot,hh,spot]
  have hz (j : Fin m) : Tendsto (fun d : ℝ => d*((j:ℝ)+1)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh : Continuous fun d : ℝ => d*((j:ℝ)+1) := by fun_prop
      simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact mul_pos hd (by positivity)
  have hlim : Tendsto (fun d : ℝ => ∑ j, c j • placed hS hQ T (i j) (k j) (y d j)) (𝓝[>] 0)
      (𝓝 (∑ j, c j • (g j).val)) := by
    refine tendsto_finsetSum _ fun j _ => Tendsto.const_smul ?_ (c j)
    rw [hg j]
    refine ((pull_near hS hQ (x j 0) (T.vector (i j) (k j) (spot (x j)))).comp
      (hz j)).congr fun d => ?_
    rw [placed,hy₀,hspot]
    rfl
  have hin (j : Fin m) : ∀ᶠ d : ℝ in 𝓝[>] 0, y d j ∈ O := by
    have hh : Continuous fun d : ℝ => y d j :=
      continuous_const.add ((continuous_single (0 : Fin 3)).comp (continuous_id.mul continuous_const))
    have h₀ := (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    rw [show y 0 j = x j by simp [y]] at h₀
    exact h₀.eventually_mem (ho.mem_nhds (hO (hx j)))
  obtain ⟨d,h₁,h₂,h₃⟩ := ((apart fun j => x j 0).and ((eventually_all.mpr hin).and
    (Metric.tendsto_nhds.mp hlim (ε/2) (half_pos hε)))).exists
  let s (j : Fin m) := y d j 0
  let e := Tuple.sort s
  have hs : Function.Injective s := by
    have he' : s = fun j : Fin m => x j 0 + d*((j:ℝ)+1) := funext fun j => hy₀ d j
    rw [he']
    exact h₁
  refine ⟨m,i ∘ e,k ∘ e,y d ∘ e,c ∘ e,fun j => ⟨hk _,h₂ _⟩,
    (Tuple.monotone_sort s).strictMono_of_injective (hs.comp e.injective),?_⟩
  have hsum : (∑ j, (c ∘ e) j • placed hS hQ T ((i ∘ e) j) ((k ∘ e) j) ((y d ∘ e) j)) =
      ∑ j, c j • placed hS hQ T (i j) (k j) (y d j) :=
    Equiv.sum_comp e fun j => c j • placed hS hQ T (i j) (k j) (y d j)
  rw [hsum,← dist_eq_norm]
  refine (dist_triangle _ (∑ j, c j • (g j).val) _).trans_lt ?_
  rw [dist_comm (∑ j, c j • (g j).val)]
  linarith only [hd,h₃]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Phase
end
