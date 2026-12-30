module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Window.Pair

/-! Averaged time-zero traces with an arbitrary nonnegative plane window. The
moments of any finite list of such marks, cut off and averaged in real time,
converge to the Wightman moment of the corresponding tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open Critical.Vacuum (moment moment_make make)
open Critical.Rotation (Plane)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Rigid.Special.Axis Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Probe
open Rigid.Special.Axis.Transfer (planePair)
open Recovery.Plane (Realization space vacuum)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Equator.Loop.Time
open scoped Topology InnerProductSpace ContDiff

theorem swap_smooth {s : Plane → ℝ} (h : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ (s ∘ Transfer.swap) :=
  h.comp Transfer.swap.toContinuousLinearEquiv.contDiff

theorem swap_compact {s : Plane → ℝ} (h : HasCompactSupport s) : HasCompactSupport (s ∘ Transfer.swap) :=
  h.comp_homeomorph Transfer.swap.toHomeomorph

/-- A smooth product test together with its time-zero trace in the law. -/
structure Mark {Q : FieldLaw 2} {M : MomentFamily 2} (hm : RepresentsMoments Q M) where
  color : Fin 2
  temporal : ℝ → ℝ
  temporal_smooth : ContDiff ℝ ∞ temporal
  temporal_compact : HasCompactSupport temporal
  spatial : Plane → ℝ
  spatial_smooth : ContDiff ℝ ∞ spatial
  spatial_compact : HasCompactSupport spatial
  spatial_nonneg : ∀ x, 0 ≤ spatial x
  spatial_mass : (∫ x, spatial x) = 1
  vector : space Q
  read : Field 2 → ℝ
  measurable : Measurable[zeroRecord] read
  real : ⇑vector.val =ᵐ[Q.toMeasure] fun w => (read w : ℂ)
  limit : Tendsto (fun m => Color.fieldLeg hm color
    (slabTest m (swap_smooth spatial_smooth) (swap_compact spatial_compact))) atTop (𝓝 vector.val)

namespace Mark

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M} (b : Mark hm)

/-- The window in the chart of the lattice. -/
def plane : Plane → ℝ := b.spatial ∘ Transfer.swap

def test : RealTest :=
  Transfer.separatedTest b.temporal_smooth b.spatial_smooth b.temporal_compact b.spatial_compact

def entry : JointField.Letter 2 (Fin 2) := (b.color,JointField.complexify b.test)

def op {c : ℝ} (hc : 0 < c) : space Q →L[ℂ] space Q := (trim Q b.measurable hc).multiplier

theorem op_self {c : ℝ} (hc : 0 < c) : IsSelfAdjoint (b.op hc) := by
  rw [IsSelfAdjoint,ContinuousLinearMap.star_eq_adjoint,op,Sequence.Reading.multiplier_adjoint]

variable {C : ℂ → space Q →L[ℂ] space Q} (H : Clock C (vacuum Q))

def pulse {c : ℝ} (hc : 0 < c) : space Q →L[ℂ] space Q :=
  average H b.temporal_smooth.continuous b.temporal_compact (b.op hc)

theorem pulse_self {c : ℝ} (hc : 0 < c) : IsSelfAdjoint (b.pulse H hc) :=
  average_self H _ _ (b.op_self hc)

/-- The trace of a standard letter with any averaging in time. -/
def ofSlice (T : Traces hm) (w : Slice) : Mark hm where
  color := w.b.color
  temporal := w.temporal
  temporal_smooth := w.smooth
  temporal_compact := w.compact
  spatial := w.b.spatial
  spatial_smooth := w.b.spatial_smooth
  spatial_compact := w.b.spatial_compact
  spatial_nonneg := w.b.spatial_nonneg
  spatial_mass := w.b.spatial_mass
  vector := T.vector w.b.color w.b.level w.b.point.2
  read := T.read w.b.color w.b.level w.b.point.2
  measurable := T.measurable _ _ _
  real := T.real _ _ _
  limit := T.limit _ _ _

end Mark

private theorem small_bound {s D P T B : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hT : T ≤ B * s^(-(2:ℝ))) :
    1 + 2 * (2 * (D + P * T)) ≤ (1 + 4 * (D + P * B)) * s^(-(2:ℝ)) := by
  have h₁ : 1 ≤ s^(-(2:ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs' (by norm_num)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₁ hD,mul_le_mul_of_nonneg_left hT hP]

section Limit

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)

local notation "C" => Margin.clock r hν hS ha hl hn hu hv ht he
local notation "H" => physical_clock r hν hS ha hl hn hu hv ht he

include hp hQ

private theorem controlled {k : ℕ} (b : Fin k → Mark hM.1) (c : ℕ → Fin k → ℝ)
    (hc : ∀ n i, 0 < c n i) (h₁ : ∀ n i, 1 ≤ c n i) :
    ∃ A, Controlled C (fun n i => (b i).op (hc n i)) A := by
  let D (i) := planePair Q (b i).plane (b i).plane 0
  let P (i) := (∫ x, (b i).plane x)^2
  obtain ⟨B,hB,hb⟩ := Transfer.tail_bound hν hS hp hQ
  let A (i) := 1 + 4 * (D i + P i * B)
  have hD (i) : 0 ≤ D i := Transfer.planePair_nonneg hν hS hp hQ (fun x => (b i).spatial_nonneg _) _
  have hP (i) : 0 ≤ P i := sq_nonneg _
  have hA (i) : 0 ≤ A i := by
    have h := add_nonneg (hD i) (mul_nonneg (hP i) hB)
    unfold A
    linarith only [h]
  refine ⟨∑ i, A i,Finset.sum_nonneg (fun i _ => hA i),fun n i s hs hs' => ?_⟩
  have hnorm := trim_bound r hν hS ha hl hn hu hv ht he hp hQ hM.1
    (swap_smooth (b i).spatial_smooth) (swap_compact (b i).spatial_compact)
    (fun x => (b i).spatial_nonneg _) (b i).limit (b i).measurable (b i).real hs (hc n i) (h₁ n i)
  have ha' : A i ≤ ∑ j, A j :=
    Finset.single_le_sum (f := A) (fun j _ => hA j) (Finset.mem_univ i)
  rw [damp,clock_heat r hν hS ha hl hn hu hv ht he hs]
  exact hnorm.trans ((small_bound hs hs' (hD i) (hP i) (hb s hs hs')).trans
    (mul_le_mul_of_nonneg_right ha' (Real.rpow_nonneg hs.le _)))

private theorem ordered {k : ℕ} (b : Fin k → Mark hM.1) (c : ℕ → Fin k → ℝ)
    (hc : ∀ n i, 0 < c n i) (htop : ∀ i, Tendsto (fun n => c n i) atTop atTop) :
    OnOrdered C (vacuum Q) (fun n i => (b i).op (hc n i)) Q (fun i => (b i).color)
      (fun x => ∏ i, (b i).spatial (x i)) := by
  intro y hy'
  have hu := PlaneWord.amplitude_clip_limit r hν hS ha hl hn hu hv ht he hp hQ hM
    (fun i => (b i).color) hy'
    (fun i => swap_smooth (b i).spatial_smooth) (fun i => swap_compact (b i).spatial_compact)
    (fun i x => (b i).spatial_nonneg _) (fun i => (b i).limit)
    (fun i => (b i).real) (fun i => (b i).measurable) c hc htop
  rw [← PlaneWord.spatial_integral_swap hν hS hp hQ (fun i => (b i).color) y
    (fun x => ∏ i, (b i).spatial (x i))]
  exact hu

/-- Marks with independent growing cutoffs have the Wightman moments. -/
theorem mark_limit {k : ℕ} (b : Fin k → Mark hM.1) (c : ℕ → Fin k → ℝ)
    (hc : ∀ n i, 0 < c n i) (h₁ : ∀ n i, 1 ≤ c n i)
    (htop : ∀ i, Tendsto (fun n => c n i) atTop atTop) :
    Tendsto (fun n => ⟪vacuum Q,(List.ofFn (fun i => (b i).pulse H (hc n i))).prod
      (vacuum Q)⟫_ℂ) atTop (𝓝 (moment W (List.ofFn fun i => (b i).entry))) := by
  obtain ⟨A,hA⟩ := controlled r hν hS ha hl hn hu hv ht he hp hQ hM b c hc h₁
  have ho := ordered r hν hS ha hl hn hu hv ht he hp hQ hM b c hc htop
  obtain ⟨hs,hsc,hsm⟩ := Transfer.separated_plane_test
    (fun i => (b i).spatial_smooth) (fun i => (b i).spatial_compact) (fun i => (b i).spatial_mass)
  obtain ⟨ht',htc⟩ := Transfer.separated_time_test (fun i => (b i).temporal_smooth)
    (fun i => (b i).temporal_compact)
  obtain ⟨hg,hgc,heq⟩ := Transfer.separated_smear_data (fun i => (b i).temporal_smooth)
    (fun i => (b i).spatial_smooth) (fun i => (b i).temporal_compact)
    (fun i => (b i).spatial_compact)
  let f (i) := JointField.complexify (b i).test
  have hw (X : Config 2 k) : SchwartzMap.productTensor f X = ((∏ i, (b i).test (X i) : ℝ) : ℂ) := by
    rw [SchwartzMap.productTensor_apply,Complex.ofReal_prod]
    rfl
  have hlim := ho.distribution H hA hs.continuous hsc hsm ht'.continuous htc hg hgc heq hM hw
  change Tendsto _ _ (𝓝 (moment W (make (fun i => (b i).color) f)))
  rw [moment_make]
  refine hlim.congr fun n => ?_
  exact Transfer.realValue_average H (fun i => (b i).op (hc n i))
    (fun i => (b i).temporal_smooth.continuous) (fun i => (b i).temporal_compact)

end Limit
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
