module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Reading
import Mathlib.Tactic.Linarith

/-! Heat gaps between bounded time-zero multipliers give the ordered joint moments of the field. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Recovery.Plane (space planeSpace futureSpace project future stationary supported vacuum vacuum_ae)
open Recovery.Plane.Embedding (translation)
open Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Selection.Letter.Packet.Field.Annulus (move move_info move_add move_zero)
open scoped ComplexInnerProductSpace Topology InnerProductSpace

variable {μ : FieldLaw 2}

/-- A sequence interleaves positive time gaps with real time-zero readings. -/
abbrev Steps (μ : FieldLaw 2) := List (ℝ × Reading μ zeroRecord)

/-- Apply the alternating heat and multiplier word, with the first pair acting last. -/
@[expose] def word (T : ℝ → space μ →L[ℂ] space μ) :
    Steps μ → space μ → space μ
  | [], g => g
  | (s,B) :: steps, g => T s (B.multiplier (word T steps g))

/-- The product of shifted readings, started at time `t`, with right endpoint `g`
at the final cumulative time. -/
@[expose] def value : Steps μ → (Field 2 → ℂ) → ℝ → Field 2 → ℂ
  | [], g, t, ω => g (move (Pi.single 0 t) ω)
  | (s,B) :: steps, g, t, ω =>
    (B.value (move (Pi.single 0 (t+s)) ω) : ℂ) * value steps g (t+s) ω

theorem value_shift (steps : Steps μ) (g : Field 2 → ℂ) (s t : ℝ) (ω : Field 2) :
    value steps g t (move (Pi.single 0 s) ω) = value steps g (t+s) ω := by
  induction steps generalizing t with
  | nil => simp only [value,move_add,← Pi.single_add]
  | cons pair steps ih =>
    obtain ⟨r,B⟩ := pair
    simp only [value,move_add,← Pi.single_add,ih,add_right_comm t r s]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {a : ℕ → Spacing} {z : Spacing → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

private def bulkWord : Steps μ → space μ → Lp ℂ 2 μ.toMeasure
  | [], g => g.val
  | (s,B) :: steps, g => timePull hν hS ha hl s (B.ambientMul (bulkWord steps g))

private theorem bulkWord_ae (steps : Steps μ) (g : space μ) :
    ⇑(bulkWord hν hS ha hl steps g) =ᵐ[μ.toMeasure] value steps g.val 0 := by
  induction steps with
  | nil =>
    simp only [bulkWord,value,Pi.single_zero,move_zero,EventuallyEq.rfl]
  | cons pair steps ih =>
    obtain ⟨s,B⟩ := pair
    let U := B.ambientMul (bulkWord hν hS ha hl steps g)
    have hs := (stationary hν hS ha hl (Pi.single 0 s)).quasiMeasurePreserving
    filter_upwards [timePull_apply hν hS ha hl s U,
      hs.ae_eq_comp (B.ambientMul_apply (bulkWord hν hS ha hl steps g)),
      hs.ae_eq_comp ih] with ω hw hB hg
    change timePull hν hS ha hl s U ω = _
    simp only [Function.comp_apply] at hB hg
    rw [hw]
    change B.ambientMul (bulkWord hν hS ha hl steps g) (move (Pi.single 0 s) ω) = _
    rw [hB,hg,value_shift]
    simp only [value,zero_add]

include hν hS ha hl in
private theorem value_congr (steps : Steps μ) {g g' : Field 2 → ℂ} (hg : g =ᵐ[μ.toMeasure] g')
    (t : ℝ) : value steps g t =ᵐ[μ.toMeasure] value steps g' t := by
  induction steps generalizing t with
  | nil =>
    exact (stationary hν hS ha hl (Pi.single 0 t)).quasiMeasurePreserving.ae_eq_comp hg
  | cons pair steps ih =>
    obtain ⟨s,B⟩ := pair
    filter_upwards [ih (t+s)] with ω hω
    simp only [value,hω]

private theorem timePull_future {s : ℝ} (hs : 0 < s) {v : Lp ℂ 2 μ.toMeasure}
    (hv : v ∈ futureSpace μ) : timePull hν hS ha hl s v ∈ futureSpace μ := by
  obtain ⟨V,hV,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hv
  have hV' : Measurable[info future] (V ∘ move (Pi.single 0 s)) := by
    refine hV.measurable.comp (move_info (Pi.single 0 s) fun y hy => ?_)
    change 0 < (y - (Pi.single 0 s : Point 2)) 0 at hy
    rw [Pi.sub_apply,Pi.single_eq_same] at hy
    change 0 < y 0
    linarith only [hy,hs]
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hV'.stronglyMeasurable,?_⟩
  exact (timePull_apply hν hS ha hl s v).trans
    ((stationary hν hS ha hl (Pi.single 0 s)).quasiMeasurePreserving.ae_eq_comp he)

include hν hS ha hl hn in
private theorem ambientMul_future (B : Reading μ zeroRecord) {v : Lp ℂ 2 μ.toMeasure}
    (hv : v ∈ futureSpace μ) : B.ambientMul v ∈ futureSpace μ := by
  have hB := supported hν hS ha hl hn (B.multiplier (vacuum μ)).property
  have hBe : ⇑(B.multiplier (vacuum μ)).val =ᵐ[μ.toMeasure] fun ω => (B.value ω : ℂ) := by
    filter_upwards [B.multiplier_apply (vacuum μ),vacuum_ae μ] with ω hw hω
    rw [hw,hω,mul_one]
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr ?_
  exact (((mem_lpMeas_iff_aestronglyMeasurable.mp hB).congr hBe).mul
    (mem_lpMeas_iff_aestronglyMeasurable.mp hv)).congr (B.ambientMul_apply v).symm

include hn in
private theorem bulkWord_project (steps : Steps μ) (hs : ∀ b ∈ steps, 0 < b.1) (g : space μ) :
    bulkWord hν hS ha hl steps g ∈ futureSpace μ ∧
    project μ (bulkWord hν hS ha hl steps g) =
      word (fun s => translation hν hS ha hl (Pi.single 0 s)) steps g := by
  induction steps with
  | nil =>
    exact ⟨supported hν hS ha hl hn g.property,
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr g.property)⟩
  | cons pair steps ih =>
    obtain ⟨s,B⟩ := pair
    have hs' := hs (s,B) List.mem_cons_self
    obtain ⟨hf,hp⟩ := ih fun b hb => hs b (List.mem_cons_of_mem _ hb)
    have h := ambientMul_future hν hS ha hl hn B hf
    refine ⟨timePull_future hν hS ha hl hs' h,?_⟩
    change project μ (timePull hν hS ha hl s (B.ambientMul (bulkWord hν hS ha hl steps g))) = _
    rw [project_timePull hν hS ha hl hn hs' h,B.project_ambientMul,hp,word]

private theorem expect_integrand (B : Reading μ zeroRecord) (steps : Steps μ) (f g : space μ) :
    (fun ω => ⟪f.val ω,B.ambientMul (bulkWord hν hS ha hl steps g) ω⟫_ℂ) =ᵐ[μ.toMeasure]
      fun ω => (starRingEnd ℂ (f.val ω)) * (B.value ω : ℂ) * value steps g.val 0 ω := by
  filter_upwards [B.ambientMul_apply (bulkWord hν hS ha hl steps g),
    bulkWord_ae hν hS ha hl steps g] with ω hB hg
  rw [hB,hg,RCLike.inner_apply]
  exact (mul_comm _ _).trans (mul_assoc _ _ _).symm

include hν hS ha hl in
/-- The joint moment of the initial reading, the shifted readings and the two L² endpoints
is absolutely integrable. -/
theorem integrable_expect (B : Reading μ zeroRecord) (steps : Steps μ) (f g : space μ) :
    Integrable (fun ω => (starRingEnd ℂ (f.val ω)) * (B.value ω : ℂ) *
      value steps g.val 0 ω) μ.toMeasure :=
  (L2.integrable_inner f.val (B.ambientMul (bulkWord hν hS ha hl steps g))).congr
    (expect_integrand hν hS ha hl B steps f g)

include hn in
/-- A heat and multiplier word with arbitrary time-zero L² endpoints reads the ordered joint moment. -/
theorem expect (B : Reading μ zeroRecord) (steps : Steps μ) (hs : ∀ b ∈ steps, 0 < b.1)
    (f g : space μ) :
    ⟪f,B.multiplier (word (fun s => translation hν hS ha hl (Pi.single 0 s)) steps g)⟫ =
    ∫ ω, (starRingEnd ℂ (f.val ω)) * (B.value ω : ℂ) * value steps g.val 0 ω ∂μ.toMeasure := by
  rw [← (bulkWord_project hν hS ha hl hn steps hs g).2,← B.project_ambientMul]
  change ⟪f,(planeSpace μ).orthogonalProjectionOnto _⟫ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,L2.inner_def]
  exact integral_congr_ae (expect_integrand hν hS ha hl B steps f g)

include hn in
/-- Vacuum matrix elements are joint moments of the real readings at the cumulative times. -/
theorem vacuum_expect (B : Reading μ zeroRecord) (steps : Steps μ) (hs : ∀ b ∈ steps, 0 < b.1) :
    ⟪vacuum μ,B.multiplier (word (fun s => translation hν hS ha hl (Pi.single 0 s)) steps (vacuum μ))⟫ =
    ∫ ω, (B.value ω : ℂ) * value steps (fun _ => 1) 0 ω ∂μ.toMeasure := by
  rw [expect hν hS ha hl hn B steps hs]
  apply integral_congr_ae
  filter_upwards [vacuum_ae μ,value_congr hν hS ha hl steps (vacuum_ae μ) 0] with ω hf hg
  rw [hf,hg,map_one,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence
end
