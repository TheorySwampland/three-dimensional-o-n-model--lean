module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Split
public import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Residual charge after two specified weak paths. This uses the
common vacuum for all retained auxiliaries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

section

open MeasureTheory NonGaussian.Bridge Chain Sector
open Chain.Signed (seen seen_zero)
open Occupation (unit)
open Scaling.Thermal.Length.Arrival (four)
open scoped ENNReal

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (y v a b : I)

def twin (F : Reading I) := act (bare G y a) (act (bare G v b) F) q

def core (X N : List I) :=
  (twin G q y v a b (seen G (bundle X) (bundle N))).toReal / (Z G q).toReal

theorem core_nonneg (X N : List I) : 0 ≤ core G q y v a b X N :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

variable {q}

theorem core_top (hq : 0 ≤ q) (hu : q ≤ 1) (X N : List I) :
    twin G q y v a b (seen G (bundle X) (bundle N)) ≠ ⊤ := by
  have h : twin G q y v a b (seen G (bundle X) (bundle N)) ≤
      Z G q * ENNReal.ofReal (four G y v a b q) := by
    refine le_trans (bare_reduce G hq _ _ _ _ _ _ (measurable_Z G) 1 ?_) ?_
    · intro r _ ht
      rw [Signed.seen,Signed.lift,one_mul]
      exact mul_le_of_le_one_right zero_le
        (ENNReal.ofReal_le_one.mpr (residual_le_one G (ht.trans hu) _ _))
    rw [one_mul]
    exact bare_four G hq hu _ _ _ _
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (Z_top G q) ENNReal.ofReal_ne_top) h

theorem core_eq (hq : 0 ≤ q) (hu : q ≤ 1) (X N : List I) :
    twin G q y v a b (seen G (bundle X) (bundle N)) =
      Z G q * ENNReal.ofReal (core G q y v a b X N) := by
  rw [core,← ENNReal.toReal_div,ENNReal.ofReal_toReal
    (ENNReal.div_ne_top (core_top G _ _ _ _ hq hu X N) (Z_pos G q).ne'),
    ENNReal.mul_div_cancel (Z_pos G q).ne' (Z_top G q)]

theorem core_bound (hq : 0 ≤ q) (hu : q ≤ 1) {B : ℝ} (hb : 0 ≤ B) (X N : List I)
    (h : twin G q y v a b (seen G (bundle X) (bundle N)) ≤ Z G q * ENNReal.ofReal B) :
    core G q y v a b X N ≤ B := by
  rw [core_eq G _ _ _ _ hq hu,ENNReal.mul_le_mul_iff_right (Z_pos G q).ne' (Z_top G q),
    ENNReal.ofReal_le_ofReal_iff hb] at h
  exact h

theorem core_empty (hq : 0 ≤ q) (hu : q ≤ 1) :
    core G q y v a b [] [] ≤ four G y v a b q := by
  refine core_bound G y v a b hq hu (Scaling.Thermal.Length.Arrival.four_nonneg ..) _ _ ?_
  rw [bundle,seen_zero]
  exact bare_four G hq hu _ _ _ _

theorem twin_sum {f : α → Reading I} (T : Finset α) (hm : ∀ i ∈ T, Measurable (f i)) :
    twin G q y v a b (fun r => ∑ i ∈ T, f i r) =
      ∑ i ∈ T, twin G q y v a b (f i) := by
  rw [twin, funext (Marks.act_sum (bare G v b) _ hm)]
  exact Marks.act_sum _ _ (f := fun i => act (bare G v b) (f i))
    (fun i hi => measurable_act _ (hm i hi)) q

theorem twin_add {F H : Reading I} (hm : Measurable F) :
    twin G q y v a b (fun r => F r + H r) =
      twin G q y v a b F + twin G q y v a b H := by
  rw [twin, funext (act_add (bare G v b) hm H)]
  exact act_add _ (measurable_act _ hm) _ _

omit [Fintype I] in
theorem twin_congr (hq : 0 ≤ q) {F H : Reading I}
    (h : ∀ r, 0 ≤ r → r ≤ q → F r = H r) :
    twin G q y v a b F = twin G q y v a b H :=
  Marks.congr _ hq fun _ hr ht => Marks.congr _ hr fun s hs hw => h s hs (hw.trans ht)

theorem one_seen (hq : 0 ≤ q) (x d : I) :
    seen G (bundle [x]) (bundle [d]) q = act (bare G x d) (Z G) q := by
  rw [Signed.seen,Signed.lift,read_simple G x d hq]
  simp only [bundle,add_zero,unit,residual_single]

theorem two_seen (hq : 0 ≤ q) (hu : q ≤ 1) (x z d e : I) :
    seen G (bundle [x,z]) (bundle [d,e]) q =
      act (bare G x d) (act (bare G z e) (Z G)) q +
      act (bare G x e) (act (bare G z d) (Z G)) q := by
  simp only [bundle,add_zero]
  rw [add_comm (unit x),Signed.seen,Signed.lift]
  change Z G q * ENNReal.ofReal (four G x z d e q) = _
  rw [pair_split G q x z d e hq,
    read_end G x d hq hu (continuous_response G z e)
      (fun _ _ _ => response_nonneg ..) (fun _ h _ => read_simple G z e h),
    read_end G x e hq hu (continuous_response G z d)
      (fun _ _ _ => response_nonneg ..) (fun _ h _ => read_simple G z d h)]
  simp only [see]
  rw [ENNReal.ofReal_add (integral_nonneg fun _ => response_nonneg ..)
      (integral_nonneg fun _ => response_nonneg ..),mul_add]

end

section
open NonGaussian.Bridge
open Scaling.Thermal.Length.Arrival (four four_nonneg)

variable {I E : Type} {X Y L T W U V A B : List I} {x z i j : I}

theorem Stock.append (h : Stock X A) (hp : Stock Y B) :
    Stock (X++Y) (A++B) := by
  obtain ⟨R,hr⟩ := h
  obtain ⟨S,hs⟩ := hp
  refine ⟨R++S,(hr.append hs).trans ?_⟩
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc R B S).append_left A

theorem Stock.perm (h : Stock X A) (hp : Y.Perm X) : Stock Y A := by
  obtain ⟨T,ht⟩ := h
  exact ⟨T,hp.trans ht⟩

theorem Stock.orbit (h : Stock X A) (hp : A.Perm B) : Stock X B := by
  obtain ⟨T,ht⟩ := h
  exact ⟨T,ht.trans (hp.append_right T)⟩

theorem Stock.left (X Y : List I) : Stock (X++Y) X := ⟨Y,.refl _⟩

theorem Stock.right (X Y : List I) : Stock (X++Y) Y := ⟨X,List.perm_append_comm⟩

theorem Selection.keep (s : Selection X U W i j)
    (ha : Stock s.marked A) (hb : Stock (s.plain++s.added) B) (ht : Stock s.aux T) :
    Stock (X++U++s.added) (A++B++T) := by
  have h₁ : Stock (X++s.added) (A++(s.plain++s.added)) := by
    rw [← List.append_assoc]
    exact ((ha.append (Stock.refl s.plain)).perm s.original).append (Stock.refl s.added)
  have h₂ : Stock U T := ((Stock.right s.retired s.aux).perm s.auxiliary).trans ht
  refine ((h₁.trans ((Stock.refl A).append hb)).append h₂).perm ?_
  rw [List.append_assoc,List.append_assoc X]
  exact List.perm_append_comm.append_left X

theorem Selection.keep_single (s : Selection X U W i j) (h : x ∈ s.marked) :
    Stock (X++U++s.added) [x] := by
  classical
  have hx := s.original.mem_iff.mpr (List.mem_append_left _ h)
  exact ((Stock.left _ _).trans (Stock.left X U)).trans ⟨_,List.perm_cons_erase hx⟩

variable [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (y v : I) (b g : ℝ)

def payment : List I → ℝ
  | [] => 0
  | [x] => four G y v x x q / b
  | x::z::T =>
      (core G q y v x z ([x,z].take T.length) T + core G q y v z x ([x,z].take T.length) T) /
        (g * b^T.length)

variable {b g}

theorem payment_nonneg (hb : 0 ≤ b) (hg : 0 ≤ g) (L : List I) :
    0 ≤ payment G q y v b g L := by
  rcases L with _ | ⟨x,_|⟨z,R⟩⟩
  · exact le_rfl
  · exact div_nonneg (four_nonneg ..) hb
  exact div_nonneg (add_nonneg (core_nonneg ..) (core_nonneg ..)) (mul_nonneg hg (pow_nonneg hb _))

theorem pay_single (hb : 0 < b) (g : ℝ) (x : I) :
    four G y v x x q = b * payment G q y v b g [x] := by
  rw [payment,mul_div_cancel₀ _ hb.ne']

theorem pay_pair (hb : 0 < b) (hg : 0 < g)
    (h : [x,z].Perm (U++V)) (ht : T.length = U.length) :
    core G q y v x z U T ≤ g * b^U.length * payment G q y v b g (U++V++T) := by
  rcases List.perm_pair.mp h.symm with he|he
  · have hU : ([x,z].take T.length) = U := by rw [he.symm,ht,List.take_append_length]
    rw [he,List.cons_append,List.cons_append,List.nil_append,payment,hU,← ht,
      mul_div_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_right (core_nonneg ..)
  have hU : ([z,x].take T.length) = U := by rw [he.symm,ht,List.take_append_length]
  rw [he,List.cons_append,List.cons_append,List.nil_append,payment,hU,← ht,
    mul_div_cancel₀ _ (by positivity)]
  exact le_add_of_nonneg_left (core_nonneg ..)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
