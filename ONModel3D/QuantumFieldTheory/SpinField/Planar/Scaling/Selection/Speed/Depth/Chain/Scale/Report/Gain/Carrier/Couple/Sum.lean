module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Telescope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local translation differences which enter at every step of a chain
sum to local translation differences at its last law. Only the number of
steps and one power of the block width are paid. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple

open Finset MeasureTheory NonGaussian Reference
open Carrier.Feedback (summed Modulo)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Classical

section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {h : Homogeneous p} {k k' : ℕ} {d d' D D' : ℝ} {F G : Hilbert p}

theorem Shifts.mono (hF : Shifts h k d D F) (hk : k' ≤ k) (hd : d' ≤ d) (hD : D ≤ D') :
    Shifts h k' d' D' F := by
  obtain ⟨c,b,hb,he⟩ := hF
  exact ⟨c,b,fun u => (hb u).mono hk hd hD,he⟩

theorem Shifts.add (hd : 0 < d) (hk : 1 ≤ k) (hF : Shifts h (2*k) d D F)
    (hG : Shifts h (2*k) d D' G) : Shifts h (2*k) d (D+D') (F+G) := by
  obtain ⟨a,b,hb,rfl⟩ := hF
  obtain ⟨a',b',hb',rfl⟩ := hG
  let f (u : ↥(box 1)) (i : Bool) := if i then b u else b' u
  let E (i : Bool) := if i then D else D'
  have hf (u : ↥(box 1)) (i : Bool) (_ : i ∈ univ) : Decays p (2*k) d (E i) (f u i) := by
    cases i
    · exact hb' u
    · exact hb u
  refine ⟨a+a',fun u => ∑ i, f u i,fun u => ?_,?_⟩
  · simpa only [Fintype.sum_bool] using! Decays.sum (hf u) (by omega)
  · have hs (u : ↥(box 1)) : summed p (∑ i, f u i) = summed p (b u)+summed p (b' u) := by
      rw [summed_sum (hf u) hd hk,Fintype.sum_bool]
      rfl
    simp only [hs,map_add,add_smul,add_sub_add_comm,sum_add_distrib]
    abel

theorem Shifts.of_modulo {m : ℕ} {v w : ∀ r, Word A r → ℝ} (hd : 0 < d) (hk : 1 ≤ k)
    (hD : 0 ≤ D) (hm : Modulo h k m d D v w) :
    Shifts h (2*k) d (m*D) (summed p v-summed p w) := by
  obtain ⟨c,e,b,he,hb,hv⟩ := hm
  let g (a : Fin m) : ↥(box 1) := ⟨e a,Critical.mem_box_norm.mpr (by exact_mod_cast he a)⟩
  refine ⟨c,fun u => ∑ a with g a = u,b a,fun u => ?_,?_⟩
  · refine (Decays.sum (fun a _ => hb a) (by omega)).mono le_rfl le_rfl ?_
    rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hD
    exact (card_le_univ _).trans_eq (Fintype.card_fin m)
  · have hs (u : ↥(box 1)) : summed p (∑ a with g a = u,b a) = ∑ a with g a = u,summed p (b a) :=
      summed_sum (fun a _ => hb a) hd hk
    rw [hv]
    simp only [hs,map_sum,← sum_sub_distrib]
    rw [← sum_fiberwise (s := univ) (g := g)
      (f := fun a => translate h (e a) (summed p (b a))-summed p (b a))]
    have hr : ∑ u, ∑ a with g a = u, (translate h (e a) (summed p (b a))-summed p (b a)) =
        ∑ u : ↥(box 1), ∑ a with g a = u, (translate h u.val (summed p (b a))-summed p (b a)) :=
      sum_congr rfl fun u _ => sum_congr rfl fun a ha => by rw [← (mem_filter.mp ha).2]
    rw [hr]
    abel

theorem Shifts.modulo {v w : ∀ r, Word A r → ℝ}
    (hF : Shifts h (2*k) d D (summed p v-summed p w)) : Modulo h k 27 d D v w := by
  obtain ⟨c,b,hb,he⟩ := hF
  have hcard : Fintype.card ↥(box 1) = 27 := by
    rw [Fintype.card_coe,box_card]
    norm_num
  let i : Fin 27 ≃ ↥(box 1) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨c,fun a => (i a).val,fun a => b (i a),fun a => ?_,fun a => hb _,?_⟩
  · exact_mod_cast Critical.mem_box_norm.mp (i a).property
  · rw [Equiv.sum_comp i fun u => translate h u.val (summed p (b u))-summed p (b u),add_assoc,← he,
      add_sub_cancel]

end

theorem Shifts.accumulate {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∀ k : ℕ, 1 ≤ k → ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r : ℕ} {K : Channel (width r) A} {ε d D : ℝ} (hc : Meet.Mixing.Interior K),
      ε ≤ η → 0 < d → 0 ≤ D → ∀ (n : ℕ) {q : ℕ → Letters A} (hh : ∀ i, Homogeneous (q i))
      (hq : ∀ i S x, 0 < entries (q i) S x) (hs : ∀ i < n, K.push (q i) = q (i+1)),
      (∀ i t : ℕ, i+t < n → ∀ m ≥ 4, Tree.Visits ν (q i).toMeasure id
        (Tree.power (Meet.Terminal.rule hc) t) m ε) →
      ∀ F : ∀ i, Hilbert (q i), Shifts (hh 0) (2*(2*k)) d D (F 0) →
      (∀ i (hi : i < n), Shifts (hh (i+1)) (2*(2*k)) d D
        (F (i+1)-advance (hh i) (hq i) (hs i hi) (F i))) →
      Shifts (hh n) (2*k) (min c (d/2)) (C*(n+1)*(width r:ℝ)^(3*n)*D) (F n) := by
  obtain ⟨η,hη,hcarry⟩ := Shifts.carry hν
  refine ⟨η,hη,fun k hk => ?_⟩
  obtain ⟨c,hc₀,C₀,hC₀,hcarry⟩ := hcarry k hk
  let C := max C₀ 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨c,hc₀,C,hC,?_⟩
  intro A _ _ _ _ r K ε d D hc hε hd hD n
  have hw : (1:ℝ) ≤ width r := by exact_mod_cast width_pos r
  have hδ : 0 < min c (d/2) := lt_min hc₀ (by positivity)
  induction n with
  | zero =>
    intro q hh hq hs hv F hF _
    refine hF.mono (by omega) ((min_le_right _ _).trans (by linarith only [hd])) ?_
    rw [Nat.cast_zero,zero_add,mul_one,Nat.mul_zero,pow_zero,mul_one]
    exact le_mul_of_one_le_left hD (le_max_right _ _)
  | succ n ih =>
    intro q hh hq hs hv F hF hF'
    let T (i : ℕ) (hi : i < n+1) : Hilbert (q (i+1)) :=
      advanceTower hh hq (F 0) (i+1) fun j hj => hs j (by omega)
    let G (i : ℕ) : Hilbert (q (i+1)) := if hi : i < n+1 then F (i+1)-T i hi else 0
    have hG (i : ℕ) (hi : i < n+1) : G i = F (i+1)-T i hi := dite_eq_left hi
    have hfirst : Shifts (hh 1) (2*(2*k)) d D (G 0) := by
      rw [hG 0 (Nat.succ_pos n)]
      exact hF' 0 (Nat.succ_pos n)
    have hnext (i : ℕ) (hi : i < n) : Shifts (hh (i+1+1)) (2*(2*k)) d D
        (G (i+1)-advance (hh (i+1)) (hq (i+1)) (hs (i+1) (by omega)) (G i)) := by
      rw [hG (i+1) (by omega),hG i (by omega),map_sub]
      have he : T (i+1) (by omega) =
          advance (hh (i+1)) (hq (i+1)) (hs (i+1) (by omega)) (T i (by omega)) := rfl
      rw [he,sub_sub_sub_cancel_right]
      exact hF' (i+1) (by omega)
    have h₁ := ih (q := fun i => q (i+1)) (fun i => hh (i+1)) (fun i => hq (i+1))
      (fun i hi => hs (i+1) (by omega)) (fun i t hi => hv (i+1) t (by omega)) G hfirst hnext
    have h₂ := hcarry (F := F 0) hc hh hq hs hε (hv 0 n (by omega)) hd hF
    have h₃ : Shifts (hh (n+1)) (2*k) (min c (d/2)) (C*(width r:ℝ)^(3*(n+1))*D)
        (T n (Nat.lt_succ_self n)) := by
      refine h₂.mono le_rfl (min_le_min le_rfl ?_) ?_
      · have := le_mul_of_one_le_right hd.le (one_le_pow₀ (n := n+1) hw)
        linarith only [this]
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity)) hD
    have he : F (n+1) = G n+T n (Nat.lt_succ_self n) := by
      rw [hG n (Nat.lt_succ_self n),sub_add_cancel]
    rw [he]
    refine (h₁.add hδ hk h₃).mono le_rfl le_rfl ?_
    have hp : (width r:ℝ)^(3*n) ≤ (width r:ℝ)^(3*(n+1)) := pow_le_pow_right₀ hw (by omega)
    calc
      _ ≤ C*(n+1)*(width r:ℝ)^(3*(n+1))*D+C*(width r:ℝ)^(3*(n+1))*D := by gcongr
      _ = _ := by push_cast; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple
