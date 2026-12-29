module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Advance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push.Mark
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! One block-summed posterior of a letter vector. The hidden function is
summed over the block, and the private change passes through the rule of
the cell at the origin. Both formulas are exact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open MeasureTheory Reference Finset
open Letter.Packet.Field.Push (address unpack readout independent signed_one central_address offset)
open Meet
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width mem_tile)
open Recovery.Layer.Band.Tree (child child_mem)
open UniqueCFT.Report (Law)
open scoped Classical RealInnerProductSpace

variable {Ω A : Type} [MeasurableSpace Ω] [Fintype A] {m : ℕ} {K : Channel (width m) A}
    {U U' : Sensor Ω A} {V : Ω → A → ℝ} {S : Finset Site}

/-- The private change after the rule of one cell. -/
def outward (U : Sensor Ω A) (K : Channel (width m) A) (T : Site → Ω → Ω) (V : Ω → A → ℝ)
    (ω : Ω) (a : A) : ℝ :=
  ∑ j : ↥K.cell, ∑ y : ↥K.cell → A,
    ((∏ k ∈ univ.erase j, (U.read ω k.val).mass (y k))*V (T j.val ω) (y j))*(K.rule y).mass a

/-- The coarse sensor applies the common rule to independent letters. -/
def Coarse (U : Sensor Ω A) (K : Channel (width m) A) (U' : Sensor Ω A) : Prop :=
  ∀ ω i a, (U'.read ω i).mass a =
    ((Law.array fun j : ↥K.cell => U.read ω (width m • i+j.val)).bind K.rule).mass a

private theorem grouped (hc : Mixing.Interior K) (U : Sensor Ω A) (S : Finset Site) (ω : Ω)
    (x : ↥S → A) (y : ↥(K.support S) → A) :
    prob U (K.support S) y ω*(K.block S y).mass x =
      readout (fun (i : ↥S) (j : ↥K.cell) => U.read ω (K.address i j).val) K.rule x
        (unpack hc S y) := by
  have he := Fintype.prod_equiv (address hc S)
    (fun z => (U.read ω (K.address z.1 z.2).val).mass (y (address hc S z)))
    (fun j => (U.read ω j.val).mass (y j)) (fun _ => rfl)
  rw [Fintype.prod_prod_type] at he
  exact congrArg (· * (K.block S y).mass x) he.symm

private theorem marks (hc : Mixing.Interior K) (hs : 0 ∈ S) (V : Site → Ω → A → ℝ)
    (y : ↥(K.support S) → A) (ω : Ω) :
    ∑ d ∈ box m, mark U (V d) (K.support S) y d ω = ∑ j : ↥K.cell,
      V j.val ω (y (K.address (⟨0,hs⟩ : ↥S) j))/
        (U.read ω (K.address (⟨0,hs⟩ : ↥S) j).val).mass (y (K.address (⟨0,hs⟩ : ↥S) j)) := by
  have he : K.cell ⊆ box m := fun _ ha => (Terminal.cell hc ⟨_,ha⟩).property
  rw [← sum_subset he (f := fun d => mark U (V d) (K.support S) y d ω) ?_,← sum_attach K.cell]
  · refine sum_congr rfl fun j _ => ?_
    have hj : j.val ∈ K.support S := (offset hc hs (Terminal.cell hc j)).mpr j.property
    rw [mark,dite_eq_left hj,show (⟨j.val,hj⟩ : ↥(K.support S)) = K.address (⟨0,hs⟩ : ↥S) j from
      Subtype.ext (central_address K hs j).symm,central_address K hs]
  · exact fun u hu hn => dite_eq_right (mt (offset hc hs ⟨u,hu⟩).mp hn)

private theorem unmarked (hc : Mixing.Interior K) (hs : 0 ∉ S) (V : Ω → A → ℝ)
    (y : ↥(K.support S) → A) (ω : Ω) {d : Site} (hd : d ∈ box m) :
    mark U V (K.support S) y d ω = 0 := by
  refine dite_eq_right fun h => hs ?_
  obtain ⟨i,hi,hw⟩ := mem_biUnion.mp h
  obtain ⟨j,hj,he⟩ := mem_image.mp hw
  have hv : child m i (Terminal.cell hc ⟨j,hj⟩) = d := he
  have hz := mem_tile.mp (child_mem m i (Terminal.cell hc ⟨j,hj⟩))
  rw [hv,show d = child m 0 ⟨d,hd⟩ by simp [child],mem_tile.mp (child_mem m 0 ⟨d,hd⟩)] at hz
  exact hz ▸ hi

private theorem combine (hc : Mixing.Interior K) (hU : Coarse U K U') (T : Site → Ω → Ω)
    (X : Ω → ℝ) (V : Ω → A → ℝ) (S : Finset Site) (x : ↥S → A) (ω : Ω) :
    ∑ y : ↥(K.support S) → A, (∑ d ∈ box m, (X (T d ω)+
      mark U (fun ω => V (T d ω)) (K.support S) y d ω)*prob U (K.support S) y ω)*(K.block S y).mass x =
      score U' (fun ω => ∑ d ∈ box m, X (T d ω)) (outward U K T V) S x ω := by
  let P (i : ↥S) (j : ↥K.cell) := U.read ω (K.address i j).val
  let H := ∑ d ∈ box m, X (T d ω)
  have hP (i : ↥S) : ((Law.array (P i)).bind K.rule).mass (x i) = (U'.read ω i.val).mass (x i) :=
    (hU ω i.val (x i)).symm
  have hprob : ∏ i, ((Law.array (P i)).bind K.rule).mass (x i) = prob U' S x ω :=
    prod_congr rfl fun i _ => hP i
  by_cases hs : 0 ∈ S
  · let i : ↥S := ⟨0,hs⟩
    let r (w : ↥S → ↥K.cell → A) (j : ↥K.cell) :=
      V (T j.val ω) (w i j)/(P i j).mass (w i j)
    have h₁ (j : ↥K.cell) : ∑ w : ↥S → ↥K.cell → A, r w j*readout P K.rule x w =
        (∑ y : ↥K.cell → A, ((∏ k ∈ univ.erase j, (U.read ω k.val).mass (y k))*
          V (T j.val ω) (y j))*(K.rule y).mass (x i))*
            ∏ l ∈ univ.erase i, (U'.read ω l.val).mass (x l) := by
      refine (signed_one P K.rule x i j (V (T j.val ω))).trans ?_
      refine congrArg₂ (· * ·) (sum_congr rfl fun y _ => ?_) (prod_congr rfl fun l _ => hP l)
      refine congrArg (· * (K.rule y).mass (x i)) (congrArg (· * _) (prod_congr rfl fun k _ => ?_))
      unfold P
      rw [central_address K hs]
    have h₂ : score U' (fun ω => ∑ d ∈ box m, X (T d ω)) (outward U K T V) S x ω =
        H*prob U' S x ω+outward U K T V ω (x i)*∏ l ∈ univ.erase i, (U'.read ω l.val).mass (x l) := by
      have he : prob U' S x ω = (U'.read ω 0).mass (x i)*
          ∏ l ∈ univ.erase i, (U'.read ω l.val).mass (x l) :=
        (mul_prod_erase univ (fun l : ↥S => (U'.read ω l.val).mass (x l)) (mem_univ i)).symm
      rw [score,add_mul,mark,dite_eq_left hs]
      refine congrArg (H*prob U' S x ω+·) ?_
      rw [he,← mul_assoc]
      exact congrArg (· * _) (div_mul_cancel₀ _ ((U'.read ω 0).positive _).ne')
    have h₃ : outward U K T V ω (x i)*∏ l ∈ univ.erase i, (U'.read ω l.val).mass (x l) =
        ∑ j, ∑ w : ↥S → ↥K.cell → A, r w j*readout P K.rule x w := by
      rw [outward,sum_mul]
      exact sum_congr rfl fun j _ => (h₁ j).symm
    rw [h₂,h₃,sum_comm,← hprob,← independent,mul_sum,← sum_add_distrib]
    refine Fintype.sum_equiv (unpack hc S) _ _ fun y => ?_
    rw [← sum_mul,sum_add_distrib,marks hc hs (fun d ω => V (T d ω)),mul_assoc,grouped hc,add_mul]
    exact congrArg (H*readout P K.rule x (unpack hc S y)+·) (sum_mul _ _ _)
  · have hz : score U' (fun ω => ∑ d ∈ box m, X (T d ω)) (outward U K T V) S x ω =
        H*prob U' S x ω := by
      rw [score,mark,dite_eq_right hs,add_zero]
    rw [hz,← hprob,← independent,mul_sum]
    refine Fintype.sum_equiv (unpack hc S) _ _ fun y => ?_
    rw [← sum_mul,sum_congr rfl fun d hd => by rw [unmarked hc hs _ y ω hd,add_zero],mul_assoc,
      grouped hc]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {p q : Letters A}
    {μ : ProbabilityMeasure Ω} {X : Ω → ℝ} {B : ℝ}

theorem posterior_word (hpos : ∀ S x, 0 < entries q S x) (hk : K.push q = p) (F : Hilbert q)
    (S : Finset Site) (x : ↥S → A) :
    ⟪(Hilbert.tests p).word S x,Reading.Reverse.posterior (Hilbert.sample q hpos) hk F⟫ =
      ∑ y : ↥(K.support S) → A,
        ⟪(Hilbert.tests q).word (K.support S) y,F⟫*(K.block S y).mass x := by
  let Q := Hilbert.sample q hpos
  let P := Hilbert.sample p (Reading.Reverse.positive hk)
  have h := Reading.Reverse.pair S Q hk P x F
  rw [← Reading.Reverse.report Q hk S x F] at h
  have h₁ : entries p S x*P.average S x (Reading.Reverse.posterior Q hk F) =
      ⟪(Hilbert.tests p).word S x,Reading.Reverse.posterior Q hk F⟫ :=
    mul_inv_cancel_left₀ (P.positive S x).ne' _
  rw [← h₁]
  refine h.trans (sum_congr rfl fun y _ => ?_)
  have h₂ : Reading.Reverse.joint K q S y x*Q.average (K.support S) y F =
      entries q (K.support S) y*(K.block S y).mass x*((entries q (K.support S) y)⁻¹*
        ⟪(Hilbert.tests q).word (K.support S) y,F⟫) := rfl
  rw [h₂]
  field_simp [(hpos (K.support S) y).ne']

theorem Reads.push {F : Hilbert q} (hF : Reads U μ F X V) (h : Inputs X V B)
    (hc : Mixing.Interior K) (hq : Homogeneous q) (hpos : ∀ S x, 0 < entries q S x)
    (hk : K.push q = p) (hU : Coarse U K U') {T : Site → Ω → Ω}
    (hT : ∀ u, MeasurePreserving (T u) μ.toMeasure μ.toMeasure)
    (hT' : ∀ u ω i, U.read (T u ω) i = U.read ω (u+i)) :
    Reads U' μ (advance hq hpos hk F) (fun ω => ∑ d ∈ box m, X (T d ω)) (outward U K T V) := by
  intro S x
  let g (y : ↥(K.support S) → A) (d : Site) (ω : Ω) :=
    (X (T d ω)+mark U (fun ω => V (T d ω)) (K.support S) y d ω)*prob U (K.support S) y ω
  have hg (y : ↥(K.support S) → A) (d : Site) : Integrable (g y d) μ.toMeasure := by
    refine (integrable_const (2*B)).mono' ?_ (.of_forall fun ω => ?_)
    · refine (((h.value.comp (hT d).measurable).add (mark_measurable U (fun a => ?_) _ y d)).mul
        (prob_measurable U _ y)).aestronglyMeasurable
      exact (h.change a).comp (hT d).measurable
    · have hB := h.nonneg ω
      change |(X (T d ω)+_)*prob U (K.support S) y ω| ≤ _
      rw [add_mul,two_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_
        (mark_bound U (fun ω a => h.bounded' (T d ω) a) hB _ y d ω))
      rw [abs_mul,abs_of_nonneg (prob_nonneg U _ y ω)]
      exact (mul_le_mul (h.bounded _) (prob_le U _ y ω) (prob_nonneg U _ y ω) hB).trans_eq
        (mul_one B)
  rw [advance_apply,posterior_word hpos hk]
  have h₁ (y : ↥(K.support S) → A) :
      ⟪(Hilbert.tests q).word (K.support S) y,blockSum hq m F⟫*(K.block S y).mass x =
        ∫ ω, (∑ d ∈ box m, g y d ω)*(K.block S y).mass x ∂μ.toMeasure := by
    rw [blockSum_apply,inner_sum,integral_mul_const,integral_finsetSum _ fun d _ => hg y d]
    refine congrArg (· * _) ?_
    rw [← sum_coe_sort (box m) fun d => ∫ ω, g y d ω ∂μ.toMeasure]
    exact sum_congr rfl fun d _ => hF.translate h hq hT hT' d.val (K.support S) y
  simp only [h₁]
  rw [← integral_finsetSum _ fun y _ => (integrable_finsetSum _ fun d _ => hg y d).mul_const _]
  exact integral_congr_ae (.of_forall fun ω => combine hc hU T X V S x ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
