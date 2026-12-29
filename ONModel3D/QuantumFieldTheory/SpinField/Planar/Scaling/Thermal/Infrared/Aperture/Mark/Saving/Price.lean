module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Price.Rate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Restoring both prefixes produces six possible unordered choices
of partners. The positional split remains valid when endpoints agree. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Price

open NonGaussian Bridge Bridge.Arm
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Dipole.Label (Far)
open NonGaussian.Qualification (amplitude)
open NonGaussian.Threshold (betaChi_pos axial free_at_chi)
open Current.Twist.Row.Label.Moment (leftWord)
open Current.Twist.Row.Aperture.Saving.Forward (kernel output tips)

open Thermal.Length
variable {τ : Length.Band}

private theorem six {I : Type} {a b c d i j : I} {R : List I} (F : I → I → Prop)
    (hp : [a,b,c,d].Perm (i::j::R)) (hs : ∀ m n, F m n → F n m)
    (hab : F a b) (hac : F a c) (had : F a d)
    (hbc : F b c) (hbd : F b d) (hcd : F c d) : F i j := by
  have hi := hp.mem_iff.mpr List.mem_cons_self
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with hi|hi|hi|hi <;> subst i
  · have hj := hp.cons_inv.mem_iff.mpr List.mem_cons_self
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl
    exacts [hab,hac,had]
  · have hj := ((List.Perm.swap a b [c,d]).trans hp).cons_inv.mem_iff.mpr List.mem_cons_self
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl
    exacts [hs _ _ hab,hbc,hbd]
  · have he : [c,a,b,d].Perm [a,b,c,d] :=
      (List.Perm.swap a c [b,d]).trans ((List.Perm.swap b c [d]).cons a)
    have hj := (he.trans hp).cons_inv.mem_iff.mpr List.mem_cons_self
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl
    exacts [hs _ _ hac,hs _ _ hbc,hcd]
  have he : [d,a,b,c].Perm [a,b,c,d] :=
    List.perm_append_comm (l₁ := [d]) (l₂ := [a,b,c])
  have hj := (he.trans hp).cons_inv.mem_iff.mpr List.mem_cons_self
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl
  exacts [hs _ _ had,hs _ _ hbd,hs _ _ hcd]

private noncomputable def total (τ : Length.Band) (x y : Site) (T A B : List Site) (i j : Site) :=
  bill τ x [i,j] T * bill τ y A (i::j::B)

variable {x y a b c d u v i j : Site} {T A B R : List Site} {C U V : ℝ} {s r : ℕ}

private theorem flip (i j : Site) (h : total τ x y T A B i j ≤ C) : total τ x y T A B j i ≤ C := by
  have he (L : List Site) : labels (j::i::L) = labels (i::j::L) := by
    rw [labels_cons,labels_cons,labels_cons,labels_cons,mul_left_comm]
  simpa only [total,bill,output,he] using h

private theorem cost {Y P N Z Q M : List Site}
    (h₁ : entry τ x Y P N ≤ U) (h₂ : entry τ y Z Q M ≤ V)
    (hx : output (x,x) [i,j] T = leftWord [x] Y P N)
    (hy : output (y,y) A (i::j::B) = leftWord [y] Z Q M) :
    total τ x y T A B i j ≤ U * V := by
  unfold total bill
  rw [hx,hy]
  exact mul_le_mul h₁ h₂ (entry_nonneg ..) ((entry_nonneg ..).trans h₁)

local macro "charge_eq" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [output,tips,leftWord,labels_cons,labels_nil,
               ofMul_mul,ofMul_div,ofMul_pow,ofMul_one]
             abel))

private theorem add (h : [x,a,b].Pairwise (Far s)) (hu : ∀ t ∈ [x,a,b], Far s u t) :
    [x,a,b,u].Pairwise (Far s) ∧ [x,a,u].Pairwise (Far s) := by
  have h₀ : ([x,a,b] ++ [u]).Pairwise (Far s) :=
    List.pairwise_append.mpr ⟨h,by simp,fun i hi j hj => by
      obtain rfl := List.mem_singleton.mp hj
      exact (hu _ hi).symm⟩
  exact ⟨h₀,h₀.sublist ((List.Sublist.cons _ (List.Sublist.refl [u])).cons_cons _ |>.cons_cons _)⟩

private theorem first (h : Rates τ r s C)
    (hx : [x,a,b].Pairwise (Far s)) (hy : [y,a,b].Pairwise (Far s))
    (hu : ∀ t ∈ [x,y,a,b], Far s u t) (hv : ∀ t ∈ [x,y,a,b], Far s v t)
    (hp : [a,b,u,v].Perm (i::j::R)) :
    total τ x y [a,a,u,v] [b] [a] i j ≤
      C^2 * amplitude (XY.freeState τ) (r/4)^3 * axial (XY.freeState τ) r * (axial (XY.freeState τ) r + twoPoint (XY.freeState τ) (u-v)) := by
  have hl {p} (h : ∀ t ∈ [x,y,a,b], Far s p t) : ∀ t ∈ [x,a,b], Far s p t :=
    fun t ht => h t (by simp at ht ⊢; tauto)
  have hr {p} (h : ∀ t ∈ [x,y,a,b], Far s p t) : ∀ t ∈ [y,a,b], Far s p t :=
    fun t ht => h t (List.mem_cons_of_mem _ ht)
  have ha : Far s x a := (List.pairwise_cons.mp hx).1 a List.mem_cons_self
  have hb : Far s y a := (List.pairwise_cons.mp hy).1 a List.mem_cons_self
  have hτ := Return.Active.band τ
  have hB := hτ.amplitude_pos (r/4)
  have hA := hτ.axial_nonneg r
  have hmul := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (hτ.twoPoint_nonneg (u-v)) : axial (XY.freeState τ) r ≤ _)
    (show 0 ≤ C^2 * amplitude (XY.freeState τ) (r/4)^3 * axial (XY.freeState τ) r by positivity)
  refine six (fun i j => total τ x y [a,a,u,v] [b] [a] i j ≤ _) hp flip ?_ ?_ ?_ ?_ ?_ ?_
  · refine (cost (h.outer x a b u v hx (hl hu) (hl hv)) (h.fixed y a hb) ?_ ?_).trans_eq ?_
    · charge_eq
    · charge_eq
    ring
  · refine (cost (h.pair x a v (add hx (hl hv)).2) (h.mixed y a b u (add hy (hr hu)).1)
      ?_ ?_).trans (le_trans (le_of_eq ?_) hmul)
    · charge_eq
    · charge_eq
    ring
  · refine (cost (h.pair x a u (add hx (hl hu)).2) (h.mixed y a b v (add hy (hr hv)).1)
      ?_ ?_).trans (le_trans (le_of_eq ?_) hmul)
    · charge_eq
    · charge_eq
    ring
  · refine (cost (h.mixed x a b v (add hx (hl hv)).1) (h.pair y a u (add hy (hr hu)).2)
      ?_ ?_).trans (le_trans (le_of_eq ?_) hmul)
    · charge_eq
    · charge_eq
    ring
  · refine (cost (h.mixed x a b u (add hx (hl hu)).1) (h.pair y a v (add hy (hr hv)).2)
      ?_ ?_).trans (le_trans (le_of_eq ?_) hmul)
    · charge_eq
    · charge_eq
    ring
  refine (cost (h.fixed x a ha) (h.outer y a b u v hy (hr hu) (hr hv)) ?_ ?_).trans_eq ?_
  · charge_eq
  · charge_eq
  ring

private theorem parts (h : [x,a,b,c,d].Pairwise (Far s)) :
    [x,a,c].Pairwise (Far s) ∧ [x,a,c,b,d].Pairwise (Far s) ∧
    [x,c,b,a].Pairwise (Far s) ∧ [x,a,d,c].Pairwise (Far s) ∧
    [x,c,d,a].Pairwise (Far s) ∧ [x,a,b,c].Pairwise (Far s) := by
  simp at h ⊢
  obtain ⟨⟨xa,xb,xc,xd⟩,⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := h
  exact ⟨⟨⟨xa,xc⟩,ac⟩,⟨⟨xa,xc,xb,xd⟩,⟨ac,ab,ad⟩,⟨bc.symm,cd⟩,bd⟩,
    ⟨⟨xc,xb,xa⟩,⟨bc.symm,ac.symm⟩,ab.symm⟩,⟨⟨xa,xd,xc⟩,⟨ad,ac⟩,cd.symm⟩,
    ⟨⟨xc,xd,xa⟩,⟨cd,ac.symm⟩,ad.symm⟩,⟨xa,xb,xc⟩,⟨ab,ac⟩,bc⟩

private theorem second (h : Rates τ r s C)
    (hx : [x,a,b,c,d].Pairwise (Far s)) (hy : [y,a,b,c,d].Pairwise (Far s))
    (hp : [a,b,c,d].Perm (i::j::R)) :
    total τ x y [a,a,c,c] [b,d] [a,c] i j ≤ C^2 * amplitude (XY.freeState τ) (r/4)^4 * axial (XY.freeState τ) r^2 := by
  obtain ⟨xac,xacbd,xcba,xadc,xcda,xabc⟩ := parts hx
  obtain ⟨yac,yacbd,ycba,yadc,ycda,yabc⟩ := parts hy
  refine six (fun i j => total τ x y [a,a,c,c] [b,d] [a,c] i j ≤ _) hp flip ?_ ?_ ?_ ?_ ?_ ?_
  · refine (cost (h.mixed x c b a xcba) (h.mixed y a d c yadc) ?_ ?_).trans_eq ?_
    · charge_eq
    · charge_eq
    ring
  · refine (cost (h.pair x a c xac) (h.twice y a c b d yacbd) ?_ ?_).trans_eq ?_
    · charge_eq
    · charge_eq
    ring
  · refine (cost (h.mixed x c d a xcda) (h.mixed y a b c yabc) ?_ ?_).trans_eq ?_
    · charge_eq
    · charge_eq
    ring
  · refine (cost (h.mixed x a b c xabc) (h.mixed y c d a ycda) ?_ ?_).trans_eq ?_
    · charge_eq
    · charge_eq
    ring
  · refine (cost (h.twice x a c b d xacbd) (h.pair y a c yac) ?_ ?_).trans_eq ?_
    · charge_eq
    · charge_eq
    ring
  · refine (cost (h.mixed x a d c xadc) (h.mixed y c b a ycba) ?_ ?_).trans_eq ?_
    · charge_eq
    · charge_eq
    ring

/-- The same separation and price work for both types of mark and all finite boxes. -/
theorem uniform :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ C ≥ (1:ℝ), ∀ (τ : Length.Band) {Λ : Finset Site} {r s : ℕ},
      0 < r → (k+2)*r ≤ s → Prices τ Λ r s C := by
  obtain ⟨k,hk,C,hC,h⟩ := rates
  refine ⟨k,hk,C^2,one_le_pow₀ hC,?_⟩
  intro τ Λ r s hr hs
  have hp := h τ hr hs
  constructor
  · intro x y a b u v hx hy hu hv i j R hij
    exact (mul_le_mul (transfer τ x [i,j] [a,a,u,v]) (transfer τ y [b] (i::j::[a]))
      (Current.Twist.Row.Aperture.Saving.Forward.nonneg ..) ((Return.Active.band τ).corr_nonneg _)).trans
      (first hp hx hy hu hv (hij.map Subtype.val))
  intro x y a b c d hx hy i j R hij
  exact (mul_le_mul (transfer τ x [i,j] [a,a,c,c]) (transfer τ y [b,d] (i::j::[a,c]))
    (Current.Twist.Row.Aperture.Saving.Forward.nonneg ..) ((Return.Active.band τ).corr_nonneg _)).trans
    (second hp hx hy (hij.map Subtype.val))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Price
