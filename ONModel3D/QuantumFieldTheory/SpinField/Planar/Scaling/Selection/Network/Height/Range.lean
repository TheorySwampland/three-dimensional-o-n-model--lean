module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Hidden
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Genuine
import Mathlib.Tactic.Linarith

/-! The hidden part in the physical vacuum space. It suffices to bound
the distance of each physical reflected vector to the magnetic range.
Its nearest magnetic vector is real and is read by one cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Range

open Critical NonGaussian MeasureTheory Filter Stress.Fixed StatisticalMechanics
open Stiffness.Markov (reindex)
open Recovery.Plane (Realization Sides face face_le space recordSpace halfSpace future past markov)
open Recovery.Strong.Mesh (field)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Plane.Embedding (lattice lattice_limit whole whole_apply realVector equal_vector
  insert pull pull_complexVector inserted_real j j_realize)
open Recovery.Plane.Transport (embed embedded)
open Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_inner complexVector_mem realPart imagPart
  realPart_mem imagPart_mem complexVector_parts)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (family Whole)
open scoped Topology InnerProductSpace ComplexInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {μ : FieldLaw 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {U : Ultrafilter ℕ}
    (q : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))

private theorem split_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H) (h : (⟪A,B⟫_ℂ).im = 0) : ‖A‖ ≤ ‖A - Complex.I • B‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [@norm_sub_sq ℂ,inner_smul_right,norm_smul,Complex.norm_I,one_mul]
  have h₀ : RCLike.re (Complex.I * ⟪A,B⟫_ℂ) = 0 := by
    change (Complex.I * ⟪A,B⟫_ℂ).re = 0
    rw [Complex.I_mul_re,h,neg_zero]
  rw [h₀,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hu : (U : Filter ℕ) ≤ atTop)

include hν hS ha hl hn hu in
/-- A real section is closest to the real part of a magnetic vector. -/
theorem real_part {v : Ultra.sections (family ν)}
    (hv : ∀ᶠ i in U, ∃ f : Lp ℝ 2 ν.toMeasure, (v.val i).val = complexVector f) (x : space μ) :
    ∃ (h : Lp ℝ 2 μ.toMeasure) (hh : h ∈ recordSpace μ),
      ‖Ultra.vector U v - Ultra.vector U (lattice q (realVector h hh))‖ ≤
        ‖Ultra.vector U v - Ultra.vector U (lattice q x)‖ := by
  let b := realPart x.val
  let c := imagPart x.val
  have hb : b ∈ recordSpace μ := realPart_mem x.property
  have hc : c ∈ recordSpace μ := imagPart_mem x.property
  refine ⟨b,hb,?_⟩
  let J := whole q hν hS ha hl hn hu
  have hx : x = realVector b hb + Complex.I • realVector c hc :=
    Subtype.ext (complexVector_parts x.val).symm
  have h₁ : (⟪Ultra.vector U v,J (realVector c hc)⟫_ℂ).im = 0 := by
    have ht := (Complex.continuous_im.tendsto _).comp
      (Ultra.inner_vector U v (lattice q (realVector c hc)))
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [hv] with i hi
    obtain ⟨f,hf⟩ := hi
    have h₂ := inserted_real q c hc i
    change (0 : ℝ) = (⟪v.val i,(lattice q (realVector c hc)).val i⟫_ℂ).im
    rw [← (insert (q.mesh i) face_le).inner_map_map,h₂]
    change (0 : ℝ) = (⟪pull (q.mesh i) (v.val i).val,_⟫_ℂ).im
    rw [hf,pull_complexVector,complexVector_inner,Complex.ofReal_im]
  have h₂ : (⟪J (realVector b hb),J (realVector c hc)⟫_ℂ).im = 0 := by
    rw [J.inner_map_map]
    change (⟪complexVector b,complexVector c⟫_ℂ).im = 0
    rw [complexVector_inner,Complex.ofReal_im]
  have hs := split_norm (Ultra.vector U v - J (realVector b hb)) (J (realVector c hc)) (by
    rw [inner_sub_left,Complex.sub_im,h₁,h₂,sub_zero])
  refine hs.trans_eq (congrArg norm ?_)
  change _ = Ultra.vector U v - J x
  rw [hx,J.map_add,J.map_smul,sub_add_eq_sub_sub]

include hν hS ha hl hn hu in
private theorem means {V V' : Set (QFTInfra.Foundation.Point 2)} {Y : Field 2 → ℝ}
    (hs : Sides V V') (hY : Cylinder V Y) {b : Lp ℝ 2 μ.toMeasure} (hb : b ∈ recordSpace μ)
    (he : ⇑b =ᵐ[μ.toMeasure] μ.toMeasure[Y | zeroRecord]) :
    ∃ y : Ultra.sections (family ν), (∀ i, ⇑(y.val i).val =ᵐ[ν.toMeasure] fun σ =>
        (ν.toMeasure[Y ∘ field S z (a i) | face] σ : ℂ)) ∧
      Ultra.vector U y = Ultra.vector U (lattice q (realVector b hb)) := by
  obtain ⟨C,hC,hc⟩ := hY.bounded
  have hm (i : ℕ) : MemLp (Y ∘ field S z (a i)) 2 ν.toMeasure :=
    hY.memLp_comp ν.toMeasure (q.measurable i)
  choose y hy hy' using fun i => Face.exists_mean (hm i) hC.le fun σ => hc (field S z (a i) σ)
  let w : Ultra.sections (family ν) := ⟨y,C,hy⟩
  refine ⟨w,hy',(equal_vector q hu (lattice_limit q hν hS ha hl hn (realVector b hb)) ?_).symm⟩
  have hn' (i : ℕ) : MemLp (ν.toMeasure[Y ∘ field S z (a i) | face]) 2 ν.toMeasure :=
    (hm i).condExp one_le_two
  have ht : Tendsto (fun i => embed (q.mesh i) ((hn' i).toLp _)) atTop (𝓝 (embed q.field b)) :=
    (Recovery.Plane.Transport.tendsto_iff
      (fun i => embedded (q.mesh i) (hn' i).coeFn_toLp) (embedded q.field he)).mpr
      (q.cylinder hν hS (markov hν hS ha hl hn) hs hY)
  have ht' := ((Complex.ofRealCLM.compLpL 2 ρ).continuous.tendsto _).comp ht
  have hi (i : ℕ) : (y i).val = complexVector ((hn' i).toLp _) :=
    Lp.ext ((hy' i).trans ((Complex.ofRealCLM.coeFn_compLp' _).trans
      ((hn' i).coeFn_toLp.fun_comp Complex.ofRealCLM)).symm)
  change Tendsto (fun i => pull (q.mesh i) (y i).val) atTop (𝓝 (pull q.field (complexVector b)))
  simp only [hi,pull_complexVector]
  exact ht'

include hν hS ha hl hn hu in
/-- Every real magnetic plane vector is approximated by conditional
means of cylinders from the future side. -/
theorem approximate (h : Lp ℝ 2 μ.toMeasure) (hh : h ∈ recordSpace μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Field 2 → ℝ) (y : Ultra.sections (family ν)), Cylinder future Y ∧
      (∀ i, ⇑(y.val i).val =ᵐ[ν.toMeasure] fun σ =>
        (ν.toMeasure[Y ∘ field S z (a i) | face] σ : ℂ)) ∧
      ‖Ultra.vector U y - Ultra.vector U (lattice q (realVector h hh))‖ ≤ ε := by
  obtain ⟨x,hx⟩ := Recovery.Plane.onto hν hS ha hl hn ⟨h,hh⟩
  obtain ⟨Y,hY,hd⟩ := Recovery.Plane.dense
    (mem_lpMeas_iff_aestronglyMeasurable.mp x.property) (Lp.memLp x.val) (sq_pos_of_pos hε)
  let F := (hY.memLp μ.toMeasure).toLp Y
  let b := (recordSpace μ).starProjection F
  have hb : b ∈ recordSpace μ := (recordSpace μ).starProjection_apply_mem F
  have he : ⇑b =ᵐ[μ.toMeasure] μ.toMeasure[Y | zeroRecord] :=
    (hY.memLp μ.toMeasure).condExpL2_ae_eq_condExp (𝕜 := ℝ) zeroRecord_le
  obtain ⟨y,hy,hy'⟩ := means q hν hS ha hl hn hu .forward hY hb he
  refine ⟨Y,y,hY,hy,?_⟩
  have hp : h = (recordSpace μ).starProjection x.val := (congrArg Subtype.val hx).symm
  have hdist : ‖b - h‖ ≤ ε := by
    rw [hp,← map_sub]
    refine ((recordSpace μ).norm_starProjection_apply_le _).trans ?_
    refine le_of_sq_le_sq ?_ hε.le
    rw [norm_sub_rev,← real_inner_self_eq_norm_sq,L2.inner_def]
    refine (le_of_eq (integral_congr_ae ?_)).trans hd.le
    filter_upwards [Lp.coeFn_sub x.val F,(hY.memLp μ.toMeasure).coeFn_toLp] with ω h₁ h₂
    rw [Real.inner_apply,h₁,Pi.sub_apply,h₂,sq]
  have hv : realVector b hb - realVector h hh =
      realVector (b-h) ((recordSpace μ).sub_mem hb hh) :=
    Subtype.ext (map_sub (Complex.ofRealCLM.compLpL 2 μ.toMeasure) b h).symm
  let J := whole q hν hS ha hl hn hu
  rw [hy']
  change ‖J (realVector b hb) - J (realVector h hh)‖ ≤ ε
  rw [← J.map_sub,hv,J.norm_map]
  change ‖complexVector (b-h)‖ ≤ ε
  rwa [Face.norm_complex]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Range
end
