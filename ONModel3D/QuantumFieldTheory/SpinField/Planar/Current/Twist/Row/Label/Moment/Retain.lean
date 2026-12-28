module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Word
public import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The negative labels set aside for rejoining may depend on the two
paths. Sum over all labelled choices before integrating the weak paths,
then select one fixed choice at a bounded combinatorial cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

section

section

open MeasureTheory NonGaussian.Bridge Chain Sector
open Chain.Signed (seen measurable_seen)
open Scaling.Thermal.Length.Arrival (four)
open scoped ENNReal

variable {I E : Type} [DecidableEq I] {N R : List I} {k : ℕ}

def reserved (N : List I) (k : ℕ) := (N.permutations.map (List.take k)).toFinset

theorem mem_reserved (hk : k ≤ N.length) :
    R ∈ reserved N k ↔ Stock N R ∧ R.length = k := by
  simp only [reserved,List.mem_toFinset,List.mem_map,List.mem_permutations]
  constructor
  · rintro ⟨U,hU,rfl⟩
    refine ⟨⟨U.drop k,by rw [List.take_append_drop];exact hU.symm⟩,?_⟩
    rw [List.length_take,hU.length_eq,min_eq_left hk]
  rintro ⟨⟨T,ht⟩,rfl⟩
  exact ⟨_,ht.symm,List.take_append_length⟩

theorem reserved_size (N : List I) (k : ℕ) :
    (reserved N k).card ≤ N.length.factorial := by
  refine (List.toFinset_card_le (N.permutations.map (List.take k))).trans ?_
  rw [List.length_map,List.length_permutations]

theorem reserved_nonempty (N : List I) (k : ℕ) : (reserved N k).Nonempty := by
  refine ⟨N.take k,?_⟩
  simp only [reserved,List.mem_toFinset,List.mem_map,List.mem_permutations]
  exact ⟨N,.refl _,rfl⟩

variable [Fintype I] [Fintype E] (G : NonGaussian.Bridge.Graph I E)
    {q : I → ℝ} (y v a b : I) {A B : ℝ} (T D X : List I)

theorem retain_sum (hq : 0 ≤ q) (hu : q ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hA : ∀ x ∈ X, ∀ a ∈ N, response G q x a ≤ A)
    (hB : ∀ x ∈ D, ∀ a b, Stock N [a,b] → four G x x a b q ≤ B)
    (hn : N.length = X.length + 2*D.length + T.length) :
    core G q y v a b (T++group D X) N ≤
      (N.length.factorial * (A^X.length * B^D.length)) *
        ∑ W ∈ reserved N T.length, core G q y v a b T W := by
  let S := reserved N T.length
  let C := (N.length.factorial : ℝ) * (A^X.length * B^D.length)
  let F (W : List I) := seen G (bundle T) (bundle W)
  have hm (W) : Measurable (F W) := measurable_seen ..
  have hc : 0 ≤ C := by unfold C; positivity
  have hs : 0 ≤ ∑ W ∈ S, core G q y v a b T W :=
    Finset.sum_nonneg fun _ _ => core_nonneg ..
  refine core_bound G y v a b hq hu (mul_nonneg hc hs) _ _ ?_
  refine le_trans (bare_reduce G hq y v a b _ (fun r => ∑ W ∈ S, F W r)
    (Finset.measurable_fun_sum _ (fun W _ => hm W)) (ENNReal.ofReal C) ?_) ?_
  · intro r hr ht
    have hh : 0 ≤ ∑ W ∈ S, residual G r (bundle T) (bundle W) :=
      Finset.sum_nonneg fun _ _ => residual_nonneg ..
    have he : residual G r (bundle (T++group D X)) (bundle N) ≤
        C * ∑ W ∈ S, residual G r (bundle T) (bundle W) := by
      rw [bundle_group]
      unfold C
      rw [mul_assoc]
      refine cost G _ hr (ht.trans hu) hh ha hb X D ?_ ?_ ?_ (Stock.refl N) hn
      · intro x hx u hu
        refine le_trans ?_ (hA _ hx _ hu)
        rw [← residual_single,← residual_single]
        exact residual_mono G ht _ _
      · exact fun x hx i j hij => (residual_mono G ht _ _).trans (hB _ hx _ _ hij)
      exact fun W hw hl => Finset.single_le_sum
        (f := fun W => residual G r (bundle T) (bundle W)) (fun _ _ => residual_nonneg ..)
        ((mem_reserved (by omega : T.length ≤ N.length)).mpr ⟨hw,hl⟩)
    simp only [F,Signed.seen,Signed.lift,← Finset.mul_sum,
      ← ENNReal.ofReal_sum_of_nonneg (s := S) (fun W _ => residual_nonneg G r (bundle T) (bundle W))]
    rw [mul_left_comm (ENNReal.ofReal C),← ENNReal.ofReal_mul hc]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal he) _
  change ENNReal.ofReal C * twin G q y v a b (fun r => ∑ W ∈ S, F W r) ≤ _
  rw [twin_sum G _ _ _ _ S (f := F) (fun W _ => hm W)]
  simp only [F,core_eq G _ _ _ _ hq hu,← Finset.mul_sum]
  rw [mul_left_comm (ENNReal.ofReal C), ENNReal.ofReal_mul hc,
    ENNReal.ofReal_sum_of_nonneg (fun W _ => core_nonneg G q y v a b T W)]

theorem retain (hq : 0 ≤ q) (hu : q ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hA : ∀ x ∈ X, ∀ a ∈ N, response G q x a ≤ A)
    (hB : ∀ x ∈ D, ∀ a b, Stock N [a,b] → four G x x a b q ≤ B)
    (hn : N.length = X.length + 2*D.length + T.length) :
    ∃ W, Stock N W ∧ W.length = T.length ∧
      core G q y v a b (T++group D X) N ≤
        (N.length.factorial:ℝ)^2 * (A^X.length * B^D.length) * core G q y v a b T W := by
  obtain ⟨W,hW,hmax⟩ := Finset.exists_max_image _ (core G q y v a b T)
    (reserved_nonempty N T.length)
  have hw := (mem_reserved (by omega : T.length ≤ N.length)).mp hW
  refine ⟨W,hw.1,hw.2,(retain_sum G y v a b T D X hq hu ha hb hA hB hn).trans ?_⟩
  have h : (∑ U ∈ reserved N T.length, core G q y v a b T U) ≤
      N.length.factorial * core G q y v a b T W := by
    refine (Finset.sum_le_card_nsmul _ _ _ hmax).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (reserved_size ..)) (core_nonneg ..)
  exact (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ (N.length.factorial:ℝ) * (A^X.length * B^D.length))).trans_eq (by ring)

end

section
open MeasureTheory NonGaussian.Bridge Chain Sector
open Chain.Signed (seen)
open Scaling.Thermal.Length.Arrival (four)
open Occupation (unit)
open scoped ENNReal

variable {I E : Type} [DecidableEq I] [Fintype I] [Fintype E]
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (y v : I)

private def pick (N : List I) : List I → ℝ
  | x::z::R => core G q y v x z R N
  | _ => 0

def weak (X N : List I) :=
  residual G q (bundle X) (bundle N + unit v + unit y)

theorem weak_nonneg (X N : List I) : 0 ≤ weak G q y v X N := residual_nonneg ..

def options (X : List I) : ℝ := X.length * ((X.length-1:ℕ):ℝ)

variable {q} {N L T D : List I} {A B : ℝ}

theorem choose_weak (hq : 0 ≤ q) (hu : q ≤ 1) (L N : List I) (hl : 2 ≤ L.length) :
    ∃ x z R, L.Perm (x::z::R) ∧
      weak G q y v L N ≤ options L * core G q y v x z R N := by
  have hn : L.permutations.toFinset.Nonempty :=
    ⟨L,List.mem_toFinset.mpr (List.mem_permutations.mpr (.refl _))⟩
  obtain ⟨M,hM,hmax⟩ := Finset.exists_max_image _ (pick G q y v N) hn
  have hm := (List.mem_permutations.mp (List.mem_toFinset.mp hM)).symm
  have ht : 2 ≤ M.length := hl.trans_eq hm.length_eq
  rcases M with _ | ⟨x,_|⟨z,R⟩⟩
  · simp at ht
  · simp at ht
  refine ⟨x,z,R,hm,?_⟩
  have hc := core_nonneg G q y v x z R N
  have ho : 0 ≤ options L := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ho hc)).mp
  apply (ENNReal.mul_le_mul_iff_right (Z_pos G q).ne' (Z_top G q)).mp
  change seen G (bundle L) (bundle N + unit v + unit y) q ≤ _
  refine le_trans (bound_draw G y v hq L (bundle N)
    (Z G q * ENNReal.ofReal (core G q y v x z R N)) ?_) ?_
  · intro i j S hs
    change twin G q y v i j (seen G (bundle S) (bundle N)) ≤ _
    rw [core_eq G _ _ _ _ hq hu]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (hmax _ (List.mem_toFinset.mpr (List.mem_permutations.mpr hs.symm)))) _
  rw [ENNReal.ofReal_mul ho,options,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  exact le_of_eq (by ring)

theorem core_perm {R S : List I} {x z : I} (h : R.Perm S) :
    core G q y v x z R N = core G q y v x z S N := by
  rw [core,core,bundle_perm h]

/-- The response at each unpaid ordinary leg is bounded by A. Each
unpaid double is bounded by B against any two remaining auxiliaries. -/
theorem choose_receiver (hq : 0 ≤ q) (hu : q ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hA : ∀ x ∈ T, ∀ a ∈ N, response G q x a ≤ A)
    (hB : ∀ x ∈ D, ∀ a b, Stock N [a,b] → four G x x a b q ≤ B)
    (hn : (group D T).length = N.length + 2) :
    (∃ x E, D.Perm (x::E) ∧
      weak G q y v (group D T) N ≤ options (group D T) * (N.length.factorial:ℝ)^2 *
        (A^T.length * B^E.length) * four G y v x x q) ∨
    (∃ x z U V E L W,
      D.Perm (U++E) ∧ T.Perm (V++L) ∧ [x,z].Perm (U++V) ∧ Stock N W ∧ W.length = U.length ∧
      weak G q y v (group D T) N ≤ options (group D T) * (N.length.factorial:ℝ)^2 *
        (A^L.length * B^E.length) * core G q y v x z U W) := by
  have ho : 0 ≤ options (group D T) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨x,z,R,hr,hc⟩ := choose_weak G y v hq hu _ N (by omega : 2 ≤ (group D T).length)
  rcases group_two hr with ⟨rfl,E,hE,he⟩ | ⟨U,V,E,L,hE,hL,ht,he⟩
  · have hl : N.length = T.length + 2*E.length + ([] : List I).length := by
      have hi := hE.length_eq
      simp only [group,List.length_append,List.length_cons,List.length_nil] at hn hi ⊢
      omega
    obtain ⟨W,_,hw,h⟩ := retain G y v x x [] E T hq hu ha hb hA
      (fun i hi => hB i (hE.mem_iff.mpr (List.mem_cons_of_mem _ hi))) hl
    have hw' : W = [] := List.length_eq_zero_iff.mp hw
    subst W
    rw [core_perm G y v he] at hc
    refine .inl ⟨x,E,hE,hc.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
      (core_empty G y v x x hq hu) (by positivity))) ho).trans_eq ?_
    ring
  have hl : N.length = L.length + 2*E.length + U.length := by
    have hi := hr.length_eq
    have hj := he.length_eq
    simp only [group,List.length_append,List.length_cons] at hn hi hj
    omega
  obtain ⟨W,hs,hw,h⟩ := retain G y v x z U E L hq hu ha hb
    (fun i hi => hA i (hL.mem_iff.mpr (List.mem_append_right _ hi)))
    (fun i hi => hB i (hE.mem_iff.mpr (List.mem_append_right _ hi))) hl
  rw [core_perm G y v he] at hc
  exact .inr ⟨x,z,U,V,E,L,W,hE,hL,ht,hs,hw,hc.trans
    ((mul_le_mul_of_nonneg_left h ho).trans_eq (by ring))⟩

end

end

section
open NonGaussian.Bridge Sector Arm
open Occupation (unit)
open StatisticalMechanics.PhaseDiagram XY XY.Current
open Scaling.Thermal.Length.Arrival (four)

variable {I E : Type} {X U W : List I} {i j : I}

def multiplicity (k : ℕ) := ((k:ℝ)+2)^2 * (k.factorial:ℝ)^2

theorem multiplicity_nonneg (k : ℕ) : 0 ≤ multiplicity k :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem multiplicity_bound (s : Selection X U W i j) (h : U.length = X.length) :
    options (group s.marked (s.plain++s.added)) * (s.aux.length.factorial:ℝ)^2 ≤
      multiplicity X.length := by
  have hi : s.aux.length ≤ X.length := by
    have hp := s.auxiliary.length_eq
    rw [List.length_append] at hp
    omega
  have he : (group s.marked (s.plain++s.added)).length = s.aux.length+2 := s.size h
  rw [options,he,multiplicity,sq ((X.length:ℝ)+2)]
  have hl : ((s.aux.length+2:ℕ):ℝ) ≤ (X.length:ℝ)+2 := by exact_mod_cast Nat.add_le_add_right hi 2
  exact mul_le_mul (mul_le_mul hl ((Nat.cast_le.mpr (Nat.sub_le _ 1)).trans hl)
    (Nat.cast_nonneg _) (by positivity)) (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Nat.factorial_le hi)) _) (sq_nonneg _) (by positivity)

private theorem pieces (b g u z : ℝ) (c d k l p s m n : ℕ)
    (hm : m = c+l+p) (hn : n = d+k+l+s) :
    b^c*g^d * (u * (g^k * (g*b)^l) * (g^s*b^p*z)) =
      u * (b^m*g^n) * z := by
  rw [hm,hn,mul_pow]
  simp only [pow_add]
  ring

variable [Fintype I] [Fintype E] [DecidableEq I] (G : NonGaussian.Bridge.Graph I E)
    {q : I → ℝ} (y v : I) {b g : ℝ}

theorem Selection.paid (s : Selection X U W i j) (Y : List I) (hU : U.length = X.length)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hb : 0 < b) (hg : 0 < g)
    (hA : ∀ x ∈ X++W, ∀ a ∈ U, response G q x a ≤ g)
    (hB : ∀ x ∈ X, ∀ a d, Stock U [a,d] → four G x x a d q ≤ g*b) :
    ∃ L, Stock (X++U++s.added) L ∧ L.length ≤ 4 ∧
      b^(s.plain.length+Y.length) * g^(1+s.extra.length) *
        weak G q y v (group s.marked (s.plain++s.added)) s.aux ≤
      multiplicity X.length * (b^(X.length+Y.length)*g^(X.length+W.length)) *
        payment G q y v b g L := by
  have hu' : Stock U s.aux := (Stock.right _ _).perm s.auxiliary
  have hx : Stock X s.marked := (Stock.left _ _).perm s.original
  have hz : Stock (X++W) (s.plain++s.added) :=
    ((Stock.right _ _).perm s.original).append ((Stock.left _ _).perm s.external)
  have hop : 0 ≤ options (group s.marked (s.plain++s.added)) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h₁ := s.original.length_eq
  have h₂ := s.external.length_eq
  rw [List.length_append] at h₁ h₂
  have h := choose_receiver G y v (T := s.plain++s.added) (D := s.marked) (N := s.aux) hq hu hg.le (mul_nonneg hg.le hb.le)
    (fun x he a ha => hA x (hz.mem he) a (hu'.mem ha))
    (fun x he a d hd => hB x (hx.mem he) a d (hu'.trans hd))
    (s.size hU)
  rcases h with ⟨x,E,hE,hr⟩ | ⟨x,z,A,B,E,T,R,hE,hT,ht,hs,hw,hr⟩
  · refine ⟨[x],s.keep_single (hE.mem_iff.mpr List.mem_cons_self),by simp,?_⟩
    have hl := hE.length_eq
    rw [List.length_cons] at hl
    rw [pay_single G q y v hb g x] at hr
    refine (mul_le_mul_of_nonneg_left hr (by positivity :
      0 ≤ b^(s.plain.length+Y.length) * g^(1+s.extra.length))).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (multiplicity_bound s hU) (by positivity :
        0 ≤ b^(X.length+Y.length)*g^(X.length+W.length))) (payment_nonneg G q y v hb.le hg.le [x]))
    have he := pieces b g (options (group s.marked (s.plain++s.added)) *
        (s.aux.length.factorial:ℝ)^2) (payment G q y v b g [x])
      (s.plain.length+Y.length) (1+s.extra.length) (s.plain++s.added).length E.length 1 0
      (X.length+Y.length) (X.length+W.length) (by omega) (by rw [List.length_append];omega)
    simpa only [pow_zero,pow_one,one_mul] using he
  have hi := hE.length_eq
  have hj := hT.length_eq
  have hk := ht.length_eq
  simp only [List.length_append,List.length_nil,List.length_cons] at hi hj hk
  refine ⟨A++B++R,s.keep ⟨E,hE⟩ ⟨T,hT⟩ hs,by simp only [List.length_append];omega,?_⟩
  have he := hr.trans (mul_le_mul_of_nonneg_left (pay_pair G q y v hb hg ht hw)
    (by positivity))
  refine (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ b^(s.plain.length+Y.length)*g^(1+s.extra.length))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (multiplicity_bound s hU) (by positivity :
      0 ≤ b^(X.length+Y.length)*g^(X.length+W.length)))
    (payment_nonneg G q y v hb.le hg.le (A++B++R)))
  have hm := pieces b g (options (group s.marked (s.plain++s.added)) *
      (s.aux.length.factorial:ℝ)^2) (payment G q y v b g (A++B++R))
    (s.plain.length+Y.length) (1+s.extra.length) T.length E.length A.length 1
    (X.length+Y.length) (X.length+W.length) (by omega) (by omega)
  simpa only [pow_one] using hm

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
