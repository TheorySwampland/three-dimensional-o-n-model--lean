module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The posterior of the vector of a function of fine letters and spins,
given the letters of the next level, is the vector of its average over
the words of the cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Function MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (child child_mem offset grouped combine group grid grouped_mass)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region width)
open Meet.Reading (Hilbert event measurable_event)
open Meet.Mixing (Interior)
open Stress.Fixed.Gap.Report (Test)
open Spin (joint)
open UniqueCFT.Report (Law)
open scoped Classical RealInnerProductSpace
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {m L : ℕ}
    {K : Channel (width m) A} {P : Sensor A 0 L} {O : Sensor A 0 (combine m L)} {ν : ProbabilityMeasure Ω}
    {p q : Letters A} {κ κ' δ δ' : ℝ}

/-- The rule of the channel as a kernel on words. -/
def rule (hc : Interior K) (y : Word A m) (b : A) : ℝ := (Meet.Terminal.rule hc 0 y).mass b

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem join_group {N : ℕ} (y : Word A (combine N m)) {j : Site} (hj : j ∈ box (combine N m)) :
    join (extend (group A N m y)) j = extend y j := by
  have hi : Block.index 0 m j ∈ box N := Recovery.Layer.Band.Tree.index_iff.mpr hj
  simp only [join,extend,hi,hj,dite_true]
  change y (grid N m (⟨Block.index 0 m j,hi⟩,offset m j)) = _
  exact congrArg y (Subtype.ext (child_offset j))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
/-- The reading of a coarse word from the words of the cells. -/
theorem block_rule (hc : Interior K) {N : ℕ} {S : Finset Site} (hS : S ⊆ box N)
    (hV : K.support S ⊆ box (combine N m)) (y : Word A (combine N m)) (x : ↥S → A) :
    (K.block S fun i => y ⟨i.val,hV i.property⟩).mass x =
      ∏ i : ↥S, rule hc (group A N m y ⟨i.val,hS i.property⟩) (x i) := by
  refine prod_congr rfl fun i _ => ?_
  change (K.rule _).mass (x i) = (K.rule _).mass (x i)
  refine congrArg (fun z => (K.rule z).mass (x i)) (funext fun j => ?_)
  exact congrArg y (Subtype.ext rfl)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem join_local {N : ℕ} {H : (Site → A) → Ω → ℝ} (hH : Local (combine N m) H) :
    Local N fun (z : Site → Word A m) σ => H (join z) σ := by
  obtain ⟨M,hM⟩ := hH.bounded
  refine ⟨fun hz => hH.letters fun j hj => ?_,fun z => hH.measurable _,M,fun z σ => hM _ σ⟩
  rw [join,join,hz _ (Recovery.Layer.Band.Tree.index_iff.mpr hj)]

/-- A weight on finitely many letters. -/
theorem weighted_words {L : ℕ} (P : Sensor A 0 L) (ν : ProbabilityMeasure Ω) {n : ℕ} {H : (Site → A) → Ω → ℝ}
    (hH : Local n H) {S : Finset Site} (hS : S ⊆ box n) (b : (↥S → A) → ℝ) :
    (∫ q, lift H q*b (S.restrict q.2) ∂joint (reader P) ν) =
      ∫ σ, ∑ u : Word A n, P.weight u σ*(H (extend u) σ*b fun i => u ⟨i.val,hS i.property⟩) ∂ν.toMeasure := by
  obtain ⟨M,hM⟩ := hH.word_test
  let F (q : Word A n × Ω) : ℝ := H (extend q.1) q.2*b fun i => q.1 ⟨i.val,hS i.property⟩
  have hF : Test F (|M| * ∑ y, |b y|) := by
    refine ⟨measurable_from_prod_countable_right fun u =>
      (show Measurable fun σ : Ω => H (extend u) σ*b (fun i : ↥S => u ⟨i.val,hS i.property⟩) from
        (hH.measurable _).mul_const _),fun q => ?_⟩
    rw [abs_mul]
    exact mul_le_mul ((hM.2 q).trans (le_abs_self M)) (single_le_sum (f := fun y => |b y|)
      (fun _ _ => abs_nonneg _) (mem_univ _)) (abs_nonneg _) (abs_nonneg _)
  rw [← joint_words P hF]
  refine integral_congr_ae (.of_forall fun q => ?_)
  change lift H q*_ = H (extend ((box n).restrict q.2)) q.1*_
  rw [hH.eq_lift]
  rfl

theorem inner_words {L : ℕ} {O : Sensor A 0 L} (h : Reported ν p O κ δ) {n : ℕ} {G : (Site → A) → Ω → ℝ} (hG : Local n G) (S : Finset Site)
    (x : ↥S → A) : ⟪(Hilbert.tests p).word S x,h.vector G⟫ =
      ∫ q, lift G q*(if S.restrict q.2 = x then 1 else 0) ∂joint (reader O) ν := by
  rw [h.word_vector hG,← integral_indicator (measurable_snd (measurable_event S x))]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have he : q ∈ Prod.snd ⁻¹' event S x ↔ S.restrict (π := fun _ => A) q.2 = x := by simp [event]
  by_cases hq : S.restrict (π := fun _ => A) q.2 = x
  · rw [Set.indicator_of_mem (he.mpr hq)]
    simp [hq]
  · rw [Set.indicator_of_notMem (mt he.mp hq)]
    simp [hq]

private theorem posterior_words (hpos : ∀ S x, 0 < entries q S x) (hk : K.push q = p) (F : Hilbert q)
    (S : Finset Site) (x : ↥S → A) :
    ⟪(Hilbert.tests p).word S x,Meet.Reading.Reverse.posterior (Hilbert.sample q hpos) hk F⟫ =
      ∑ y : ↥(K.support S) → A, ⟪(Hilbert.tests q).word (K.support S) y,F⟫*(K.block S y).mass x := by
  let Q := Hilbert.sample q hpos
  let P := Hilbert.sample p (Meet.Reading.Reverse.positive hk)
  have h := Meet.Reading.Reverse.pair S Q hk P x F
  rw [← Meet.Reading.Reverse.report Q hk S x F] at h
  have h₁ : entries p S x*P.average S x (Meet.Reading.Reverse.posterior Q hk F) =
      ⟪(Hilbert.tests p).word S x,Meet.Reading.Reverse.posterior Q hk F⟫ :=
    mul_inv_cancel_left₀ (P.positive S x).ne' _
  rw [← h₁]
  refine h.trans (sum_congr rfl fun y _ => ?_)
  have h₂ : Meet.Reading.Reverse.joint K q S y x*Q.average (K.support S) y F =
      entries q (K.support S) y*(K.block S y).mass x*((entries q (K.support S) y)⁻¹*
        ⟪(Hilbert.tests q).word (K.support S) y,F⟫) := rfl
  rw [h₂]
  field_simp [(hpos (K.support S) y).ne']

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- Words of cells and their rule, for fixed spins. -/
private theorem spread_words (hc : Interior K) (hu : Under (grouped P m) O (rule hc)) {N : ℕ}
    {H : (Site → A) → Ω → ℝ} (hH : Local (combine N m) H) {S : Finset Site} (hS : S ⊆ box N)
    (hV : K.support S ⊆ box (combine N m)) (x : ↥S → A) (σ : Ω) :
    ∑ w : Word A N, O.weight w σ*(drop (grouped P m) O (rule hc) N (fun z σ => H (join z) σ) (extend w) σ*
      (if (fun i : ↥S => w ⟨i.val,hS i.property⟩) = x then 1 else 0)) =
    ∑ u : Word A (combine N m), P.weight u σ*(H (extend u) σ*
      (K.block S fun i => u ⟨i.val,hV i.property⟩).mass x) := by
  let W (z : Word (Word A m) N) : ℝ := ∏ i : ↥S, rule hc (z ⟨i.val,hS i.property⟩) (x i)
  have h₁ : ∑ u : Word A (combine N m), P.weight u σ*(H (extend u) σ*
      (K.block S fun i => u ⟨i.val,hV i.property⟩).mass x) =
        ∑ z : Word (Word A m) N, (grouped P m).weight z σ*(H (join (extend z)) σ*W z) := by
    refine Fintype.sum_equiv (group A N m) _ _ fun u => ?_
    rw [grouped_mass,block_rule hc hS hV]
    refine congrArg (P.weight u σ*·) (congrArg (· * _) (congrFun (hH.letters fun j hj => ?_) σ))
    exact (join_group u hj).symm
  rw [h₁]
  let e (i : ↥S) : ↥(box N) := ⟨i.val,hS i.property⟩
  have he : Injective e := fun a b h => Subtype.ext (congrArg (fun u : ↥(box N) => u.val) h)
  have h₂ (z : Word (Word A m) N) : ∑ w : Word A N, (∏ i, rule hc (z i) (w i))*
      (if (fun i : ↥S => w (e i)) = x then (1:ℝ) else 0) = W z := by
    refine (sum_inj he (fun i b => rule hc (z i) b) (fun i => hu.total (z i)) fun y => if y = x then (1:ℝ) else 0).trans ?_
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    rfl
  have h₃ (w : Word A N) (z : Word (Word A m) N) :
      O.weight w σ*∏ i, odds (grouped P m) O (rule hc) σ i.val (extend w i.val) (z i) =
        (grouped P m).weight z σ*∏ i, rule hc (z i) (w i) := by
    change (∏ i, (O.read σ i.val).mass (w i))*_ = (∏ i, ((grouped P m).read σ i.val).mass (z i))*_
    rw [← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [show extend w i.val = w i from congrFun (restrict_extend w) i]
    exact odds_mul ..
  have h₄ (w : Word A N) : O.weight w σ*(drop (grouped P m) O (rule hc) N (fun z σ => H (join z) σ) (extend w) σ*
      (if (fun i : ↥S => w ⟨i.val,hS i.property⟩) = x then 1 else 0)) =
        ∑ z : Word (Word A m) N, (grouped P m).weight z σ*H (join (extend z)) σ*
          ((∏ i, rule hc (z i) (w i))*(if (fun i : ↥S => w (e i)) = x then (1:ℝ) else 0)) := by
    rw [drop,sum_mul,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have h₅ := h₃ w z
    calc
      _ = (O.weight w σ*∏ i, odds (grouped P m) O (rule hc) σ i.val (extend w i.val) (z i))*
          H (join (extend z)) σ*(if (fun i : ↥S => w (e i)) = x then (1:ℝ) else 0) := by ring
      _ = _ := by rw [h₅]; ring
  rw [sum_congr rfl fun w _ => h₄ w,sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum,h₂,mul_assoc]

theorem transfer (h : Reported ν p O κ δ) (h' : Reported ν q P κ' δ') (hc : Interior K) (hk : K.push q = p)
    (hu : Under (grouped P m) O (rule hc)) {N : ℕ} {H : (Site → A) → Ω → ℝ} (hH : Local (combine N m) H) :
    h.vector (drop (grouped P m) O (rule hc) N fun z σ => H (join z) σ) =
      Meet.Reading.Reverse.posterior (Hilbert.sample q h'.entries_pos) hk (h'.vector H) := by
  refine Spin.word_ext h.entries_pos fun S x => ?_
  obtain ⟨n₀,hn₀⟩ := (eventually_subset_box S).exists
  let M := max N n₀
  have hS : S ⊆ box M := hn₀.trans (Critical.Cut.box_subset (le_max_right _ _))
  have hNM : combine N m ≤ combine M m := Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_left _ _)) _
  have hV : K.support S ⊆ box (combine M m) := (biUnion_subset_biUnion_of_subset_left _ hS).trans
    (Meet.Terminal.support hc M)
  have hH' : Local (combine M m) H := hH.mono hNM
  rw [← drop_box hu (le_max_left N n₀) (join_local hH),inner_words h (drop_local hu (join_local hH')),
    weighted_words O ν (drop_local hu (join_local hH')) hS fun y => if y = x then 1 else 0,
    posterior_words h'.entries_pos hk]
  simp only [spread_words hc hu hH' hS hV x]
  rw [← weighted_words P ν hH' hV fun y => (K.block S y).mass x]
  have hi (y : ↥(K.support S) → A) : Integrable (fun q => lift H q*(if (K.support S).restrict q.2 = y then 1 else 0)*
      (K.block S y).mass x) (joint (reader P) ν) := by
    obtain ⟨M',hM'⟩ := hH.test
    refine ((hM'.integrable _).mul_bdd (c := 1) ?_ (.of_forall fun q => ?_)).mul_const _
    · exact ((measurable_of_finite fun z : ↥(K.support S) → A => if z = y then (1:ℝ) else 0).comp
        ((Finset.measurable_restrict _).comp measurable_snd)).aestronglyMeasurable
    · split_ifs <;> simp
  simp only [inner_words h' hH,← integral_mul_const]
  rw [← integral_finsetSum _ fun y _ => hi y]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [sum_eq_single ((K.support S).restrict q.2)]
  · simp
  · intro y _ hy
    simp [hy.symm]
  · exact fun hn => absurd (mem_univ _) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
