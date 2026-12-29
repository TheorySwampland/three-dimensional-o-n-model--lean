module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Gather
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Constants and unit translation differences with local potentials.
Any number of block posteriors maps this class into itself: a carry of
one unit is again a unit, and the fine positions with a common carry
are transported together. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple

open Finset MeasureTheory NonGaussian Reference
open Carrier.Feedback (summed)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate turn)
open Real (exp)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos index)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- A constant and one local translation difference in every unit direction. -/
@[expose] def Shifts {p : Letters A} (h : Homogeneous p) (k : ℕ) (d D : ℝ) (F : Hilbert p) :
    Prop :=
  ∃ (c : ℝ) (b : ↥(box 1) → ∀ r, Word A r → ℝ), (∀ u, Decays p k d D (b u)) ∧
    F = c • (Hilbert.tests p).one +
      ∑ u, (translate h u.val (summed p (b u))-summed p (b u))

variable [Nonempty A] {r : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A}

/-- The posterior of several steps as one linear map. -/
theorem linear (hq : ∀ i S x, 0 < entries (q i) S x) (t : ℕ)
    (hs : ∀ i < t, K.push (q i) = q (i+1)) :
    ∃ L : Hilbert (q 0) →L[ℝ] Hilbert (q t), (∀ F, Spatial.tower hq F t hs = L F) ∧
      L (Hilbert.tests (q 0)).one = (Hilbert.tests (q t)).one := by
  induction t with
  | zero => exact ⟨ContinuousLinearMap.id ℝ _,fun _ => rfl,rfl⟩
  | succ t ih =>
    obtain ⟨L,hL,hL'⟩ := ih fun i hi => hs i (Nat.lt_succ_of_lt hi)
    let R := Meet.Reading.Reverse.posterior (Hilbert.sample (q t) (hq t))
      (hs t (Nat.lt_succ_self _))
    refine ⟨R.comp L,fun F => ?_,?_⟩
    · exact congrArg R (hL F)
    · rw [ContinuousLinearMap.comp_apply,hL']
      exact Meet.Reading.Reverse.constant _ _

theorem carry_mem {e : ℕ} (d : ↥(box e)) (v : ↥(box 1)) :
    index 0 e (d.val+v.val) ∈ box 1 := by
  refine Tree.index_iff.mpr ?_
  rw [Critical.mem_box_norm]
  refine (norm_add_le _ _).trans ((add_le_add (Critical.mem_box_norm.mp d.property)
    (Critical.mem_box_norm.mp v.property)).trans ?_)
  have hw : 0 < width e := width_pos e
  have : e+1 ≤ Tree.combine 1 e := by
    unfold Tree.combine
    omega
  exact_mod_cast this

private noncomputable def part (e : ℕ) (v w : ↥(box 1)) : Finset Site :=
  (univ.filter fun d : ↥(box e) => (⟨index 0 e (d.val+v.val),carry_mem d v⟩ : ↥(box 1)) = w).image
    fun d => (turn e v.val d).val

private theorem part_subset (e : ℕ) (v w : ↥(box 1)) : part e v w ⊆ box e := by
  intro x hx
  obtain ⟨d,_,rfl⟩ := mem_image.mp hx
  exact (turn e v.val d).property

/-- The carries of one unit translation through several steps. -/
private theorem carried (hh : ∀ i, Homogeneous (q i)) (hq : ∀ i S x, 0 < entries (q i) S x)
    (t : ℕ) (hs : ∀ i < t+1, K.push (q i) = q (i+1)) (v : ↥(box 1)) (S : Hilbert (q 0)) :
    advanceTower hh hq (translate (hh 0) v.val S-S) (t+1) hs =
      ∑ w : ↥(box 1), (translate (hh (t+1)) w.val (Spatial.tower hq
        (∑ u ∈ part (Tree.extent r t) v w, translate (hh 0) u S) (t+1) hs)-
          Spatial.tower hq (∑ u ∈ part (Tree.extent r t) v w, translate (hh 0) u S) (t+1) hs) := by
  let e := Tree.extent r t
  obtain ⟨L,hL,_⟩ := linear hq (t+1) hs
  let G (d : ↥(box e)) := L (translate (hh 0) (turn e v.val d).val S)
  let g (d : ↥(box e)) : ↥(box 1) := ⟨index 0 e (d.val+v.val),carry_mem d v⟩
  have hpart (w : ↥(box 1)) : Spatial.tower hq (∑ u ∈ part e v w, translate (hh 0) u S)
      (t+1) hs = ∑ d with g d = w, G d := by
    rw [hL,map_sum,part,sum_image]
    exact fun a _ b _ h => (turn e v.val).injective (Subtype.ext h)
  have hmove (d : ↥(box e)) : L (translate (hh 0) d.val (translate (hh 0) v.val S)) =
      translate (hh (t+1)) (g d).val (G d) := by
    rw [← translate_apply_add]
    have hi : width r^(t+1) • (g d).val+(turn e v.val d).val = d.val+v.val := by
      rw [← Tree.width_extent]
      exact add_sub_cancel _ _
    rw [← hi,translate_apply_add,← hL,tower_translate hh hq _ _ hs,hL]
  rw [advanceTower_eq,hL,blockSum_apply,map_sum]
  simp only [map_sub,hmove,sum_sub_distrib]
  have h₁ : ∑ d : ↥(box e), L (translate (hh 0) d.val S) = ∑ d, G d :=
    (Equiv.sum_comp (turn e v.val) fun d => L (translate (hh 0) d.val S)).symm
  rw [h₁]
  simp only [e] at hpart
  simp only [hpart,map_sum]
  rw [← sum_fiberwise (s := univ) (g := g) (f := fun d => translate (hh (t+1)) (g d).val (G d)),
    ← sum_fiberwise (s := univ) (g := g) (f := G)]
  refine congrArg (· - _) (sum_congr rfl fun w _ => sum_congr rfl fun d hd => ?_)
  rw [(mem_filter.mp hd).2]

theorem Shifts.carry {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∀ k : ℕ, 1 ≤ k → ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r t : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {ε d D : ℝ}
      {F : Hilbert (q 0)} (hc : Meet.Mixing.Interior K) (hh : ∀ i, Homogeneous (q i))
      (hq : ∀ i S x, 0 < entries (q i) S x) (hs : ∀ i < t+1, K.push (q i) = q (i+1)),
      ε ≤ η →
      (∀ n ≥ 4, Tree.Visits ν (q 0).toMeasure id
        (Tree.power (Meet.Terminal.rule hc) t) n ε) →
      0 < d → Shifts (hh 0) (2*(2*k)) d D F →
      Shifts (hh (t+1)) (2*k) (min c (d*(width r:ℝ)^(t+1)/2)) (C*(width r:ℝ)^(3*(t+1))*D)
        (advanceTower hh hq F (t+1) hs) := by
  obtain ⟨η,hη,hg⟩ := Transport.gather hν
  refine ⟨η,hη,fun k hk => ?_⟩
  obtain ⟨c,hc₀,C,hC,hg⟩ := hg k hk
  refine ⟨c,hc₀,27*C,by positivity,?_⟩
  intro A _ _ _ _ r t K q ε d D F hc hh hq hs hε hv hd hF
  obtain ⟨a,b,hb,rfl⟩ := hF
  let e := Tree.extent r t
  choose g hg hg' using fun u w : ↥(box 1) =>
    hg hc (hh 0) hq hs hε hv hd (hb u) (part e u w) (part_subset e u w)
  obtain ⟨L,hL,hL'⟩ := linear hq (t+1) hs
  let δ := min c (d*(width r:ℝ)^(t+1)/2)
  have hδ : 0 < δ := lt_min hc₀ (by have := width_pos r; positivity)
  have hcard : (univ : Finset ↥(box 1)).card = 27 := by
    rw [card_univ,Fintype.card_coe,box_card]
    norm_num
  have hlin (X Y : Hilbert (q 0)) : advanceTower hh hq (X+Y) (t+1) hs =
      advanceTower hh hq X (t+1) hs+advanceTower hh hq Y (t+1) hs := by
    simp only [advanceTower_eq,hL,map_add]
  have hsum (X : ↥(box 1) → Hilbert (q 0)) : advanceTower hh hq (∑ u, X u) (t+1) hs =
      ∑ u, advanceTower hh hq (X u) (t+1) hs := by
    simp only [advanceTower_eq,hL,map_sum]
  have hone : advanceTower hh hq (a • (Hilbert.tests (q 0)).one) (t+1) hs =
      ((box e).card*a) • (Hilbert.tests (q (t+1))).one := by
    have hblock : blockSum (hh 0) e (Hilbert.tests (q 0)).one =
        ((box e).card:ℝ) • (Hilbert.tests (q 0)).one := by
      simp only [blockSum_apply,Meet.Restart.Layer.translate_one,sum_const,card_univ,
        Fintype.card_coe,Nat.cast_smul_eq_nsmul]
    rw [advanceTower_eq,hL,map_smul,map_smul,hblock,map_smul,hL',smul_smul,mul_comm]
  refine ⟨(box e).card*a,fun w => ∑ u, g u w,fun w => ?_,?_⟩
  · refine (Decays.sum (fun u _ => hg u w) (by omega)).mono le_rfl le_rfl ?_
    rw [sum_const,hcard,nsmul_eq_mul]
    exact (by push_cast; ring :
      ((27:ℕ):ℝ)*(C*(width r:ℝ)^(3*(t+1))*D) = 27*C*(width r:ℝ)^(3*(t+1))*D).le
  · rw [hlin,hone,hsum]
    congr 1
    have hw (w : ↥(box 1)) : summed (q (t+1)) (∑ u, g u w) = ∑ u, summed (q (t+1)) (g u w) :=
      summed_sum (fun u _ => hg u w) hδ hk
    simp only [hw,map_sum,← sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [carried hh hq t hs]
    exact sum_congr rfl fun w _ => by rw [hg' u w]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple
