module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Crossing

/-! Crossing a Lipschitz height supplies distinct translates of
the small window. Work before the first visit to the field, and
select points where the running maximum increases. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open Critical NonGaussian
open NonGaussian.Bridge (ordinary_last_step)
open Weak (target ghost priorMark)
open scoped ENNReal Classical

variable {I E : Type} {p : I → Site} {s t L n : ℕ} {F : Site → ℝ} {U : ℝ}

structure Surface (F : Site → ℝ) (U : ℝ) (s t n : ℕ) : Prop where
  positive : 0 < U
  lip : ∀ x y, F x ≤ F y + U * ‖x-y‖
  inside : ∀ x, 0 ≤ F x → ‖x‖ + t ≤ 2*(s:ℝ)
  finish : ∀ x ∈ box s, 4 * (n:ℝ) * t * U ≤ F x

def Plan.Records (a : Plan p s t L) (F : Site → ℝ) (cap : ℝ) : Prop :=
  ∀ (u : List (Option I)) (y : I), (∀ i ∈ u, i ≠ none) →
    (∀ i, some i ∈ u → F (p i) ≤ F (p y)) →
    0 ≤ F (p y) → F (p y) < cap → ∀ d ∈ box t, ∀ v, a.field (p y-d) (u ++ some y :: v) = 1

variable [Fintype I] [Fintype E] [DecidableEq I]
    {G : Bridge.Graph I E} {S : Finset I} {h : ℝ} {hh : 0 ≤ h}
    {Q : Option I → ℝ} {x : I} {w : List (Option I)}

theorem Surface.passage (sf : Surface F U s t n) (hx : p x ∉ box (2*s))
    (hs : ∀ i j, G.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i - p j‖ = 1)
    (hw : Bridge.ordinary (ghost G S hh) Q (some x) none w ≠ 0)
    (hit : Height.First (target p 0 s) (· ≠ none) w)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 4 * (n:ℝ) * t * U) :
    ∃ (y : I) (u v : List (Option I)), w = u ++ some y :: v ∧
      d ≤ F (p y) ∧ F (p y) < d + U ∧ (∀ i ∈ u, i ≠ none) ∧
      ∀ i, some i ∈ u → F (p i) ≤ F (p y) := by
  let A (j : Option I) := j.elim False (fun i => d ≤ F (p i))
  have he : Height.First A (· ≠ none) w := by
    refine hit.weaken ?_ (fun _ hh => hh)
    rintro (_|i) hi
    · exact False.elim hi
    change p i - 0 ∈ box s at hi
    rw [sub_zero] at hi
    exact hd'.trans (sf.finish _ hi)
  obtain ⟨u,_|y,v,rfl,hy,hpre,hq⟩ := he.split
  · exact False.elim hy
  change d ≤ F (p y) at hy
  have hy' : p y ∈ box (2*s) := by
    rw [mem_box_norm,Nat.cast_mul,Nat.cast_two]
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (sf.inside _ (hd.trans hy))
  have hb (i : I) (hi : some i ∈ u) : F (p i) < d := lt_of_not_ge (hpre _ hi)
  refine ⟨y,u,v,rfl,hy,?_,hq,fun i hi => (hb i hi).le.trans hy⟩
  have hne : some x ≠ some y := fun e => hx ((Option.some.inj e).symm ▸ hy')
  obtain ⟨_|i,hi,hi'⟩ := ordinary_last_step hne hw
  · exact (hq _ hi rfl).elim
  rw [Weak.ghost_jump] at hi'
  have hl := sf.lip (p y) (p i)
  rw [norm_sub_rev,hs _ _ hi' hy',mul_one] at hl
  linarith only [hl,hb _ hi]

theorem Surface.disjoint (sf : Surface F U s t n) (ht : 1 ≤ t)
    {i j : ℕ} {x y u v : Site} (hij : i < j)
    (hx : F x < 4 * (i:ℝ) * t * U + U) (hy : 4 * (j:ℝ) * t * U ≤ F y)
    (hu : u ∈ box t) (hv : v ∈ box t) : x-u ≠ y-v := by
  intro he
  have he' : y-x = v-u := by
    calc
      _ = (y-v)-(x-u)+(v-u) := by abel
      _ = _ := by rw [he,sub_self,zero_add]
  have hd : ‖y-x‖ ≤ (t:ℝ)+t := by
    rw [he']
    exact (norm_sub_le _ _).trans (add_le_add (mem_box_norm.mp hv) (mem_box_norm.mp hu))
  have h₀ := sf.positive
  have h₁ : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ (t:ℝ) * U by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr ht) h₀.le
  have h₄ := (sf.lip y x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd h₀.le))
  linarith only [hx,hy,h₂,h₃,h₄,h₀]

theorem Plan.supply_records (a : Plan p s t L) (hf : a.Records F (4*(n:ℝ)*t*U+U))
    (sf : Surface F U s t n) (ht : 1 ≤ t) (hx : p x ∉ box (2*s))
    (hs : ∀ i j, G.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i - p j‖ = 1) :
    a.Supply (ghost G S hh) Q x ((n:ℝ≥0∞) * (box t).card) := by
  intro w hw hit
  have hu := sf.positive
  have pick (k : Fin n) :
      ∃ y : I, 4 * (k.val:ℝ) * t * U ≤ F (p y) ∧
        F (p y) < 4 * (k.val:ℝ) * t * U + U ∧
        ∀ d ∈ box t, p y-d ∈ box (2*s) ∧ a.field (p y-d) w = 1 ∧
          priorMark none (target p (p y-d) t) w = 1 := by
    have h₁ : 0 ≤ 4 * (k.val:ℝ) * t * U := by positivity
    have h₂ : 4 * (k.val:ℝ) * t * U ≤ 4 * (n:ℝ) * t * U := by
      have hk : (k.val:ℝ) ≤ n := Nat.cast_le.mpr k.isLt.le
      gcongr
    obtain ⟨y,u,v,hv,hy,hy',hq,hprev⟩ := sf.passage hx hs hw hit h₁ h₂
    refine ⟨y,hy,hy',fun d hd => ⟨?_,?_,?_⟩⟩
    · rw [mem_box_norm,Nat.cast_mul,Nat.cast_two]
      exact (norm_sub_le _ _).trans ((add_le_add le_rfl (mem_box_norm.mp hd)).trans
        (sf.inside _ (h₁.trans hy)))
    · rw [hv]
      exact hf u y hq hprev (h₁.trans hy) (hy'.trans_le (add_le_add h₂ le_rfl)) d hd v
    · have he : target p (p y-d) t (some y) := by
        change p y-(p y-d) ∈ box t
        rwa [sub_sub_cancel]
      rw [hv,priorMark,ite_eq_left]
      have hn : ∀ i ∈ u ++ [some y], i ≠ none := by
        simpa only [List.forall_mem_append,List.forall_mem_singleton] using
          And.intro hq (show some y ≠ none by simp)
      have hm : some y ∈ u ++ [some y] := by simp
      rw [show u ++ some y :: v = (u ++ [some y]) ++ v by simp]
      exact (Height.first_suffix_iff ⟨_,hm,he⟩).mpr (Height.first_of_forall hm he hn)
  choose y hy hy' hrec using pick
  let T := (Finset.univ : Finset (Fin n)) ×ˢ box t
  have hc : (∑ _ ∈ T, (1:ℝ≥0∞)) = (n:ℝ≥0∞) * (box t).card := by simp [T]
  rw [← hc]
  refine Finset.sum_le_sum_of_injOn (fun v => p (y v.1)-v.2) ?_ ?_ ?_ (fun _ _ _ => zero_le)
  · rintro ⟨i,d⟩ hi ⟨j,e⟩ hj he
    have hd := (Finset.mem_product.mp hi).2
    have hf := (Finset.mem_product.mp hj).2
    rcases lt_trichotomy i.val j.val with hlt|heq|hgt
    · exact (sf.disjoint ht hlt (hy' i) (hy j) hd hf he).elim
    · have hij := Fin.ext heq
      subst j
      exact Prod.ext rfl (sub_right_inj.mp he)
    · exact (sf.disjoint ht hgt (hy' j) (hy i) hf hd he.symm).elim
  · refine Finset.image_subset_iff.mpr fun v hv => ?_
    exact (hrec v.1 v.2 (Finset.mem_product.mp hv).2).1
  · intro v hv
    obtain ⟨_,h₁,h₂⟩ := hrec v.1 v.2 (Finset.mem_product.mp hv).2
    rw [h₁,h₂,one_mul]


section Endpoint
omit [Fintype I] [DecidableEq I]

open Current.Twist.Row.Jump (tile)

variable {W : Site → List (Option I) → ℝ≥0∞}

def Stable (p : I → Site) (s t L : ℕ) (W : Site → List (Option I) → ℝ≥0∞) : Prop :=
  ∀ z ∈ box (2*s), ∀ i ∈ tile t z, ∀ (u : List (Option I)) y, target p z (L*t) y →
    ∀ v, W i (u ++ y :: v) = W i (u ++ [y])

noncomputable def flag (W : Site → List (Option I) → ℝ≥0∞) (t : ℕ) (z : Site)
    (w : List (Option I)) : ℝ≥0∞ :=
  if ∀ i ∈ tile t z, W i w = 1 then 1 else 0

theorem Stable.flag_eq (h : Stable p s t L W) (z : Site) (hz : z ∈ box (2*s))
    (e : Bridge.Cut (target p z (L*t)) (· ≠ none)) (v : List (Option I)) :
    flag W t z (e.word v) = flag W t z (e.word []) := by
  unfold flag
  apply if_congr _ rfl rfl
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  change W i (e.val.1 ++ e.val.2 :: v) = 1 ↔ W i (e.val.1 ++ [e.val.2]) = 1
  rw [h z hz i hi _ _ e.property.1 v]

noncomputable def Stable.plan (h : Stable p s t L W) : Plan p s t L where
  field := flag W t
  ordinary := W
  charge z e := flag W t z (e.word [])
  before z hz e v := (h.flag_eq z hz e v).le
  after z hz i hi e v := by
    unfold flag
    split
    · rename_i hm
      change 1 ≤ W i (e.val.1 ++ e.val.2 :: v)
      rw [h z hz i hi _ _ e.property.1 v]
      exact (hm i hi).ge
    exact zero_le

def Preserves (p : I → Site) (s t : ℕ) (F : Site → ℝ) (cap : ℝ)
    (W : Site → List (Option I) → ℝ≥0∞) : Prop :=
  ∀ (u : List (Option I)) (y : I), (∀ i ∈ u, i ≠ none) →
    (∀ i, some i ∈ u → F (p i) ≤ F (p y)) →
    0 ≤ F (p y) → F (p y) < cap → ∀ z ∈ box (2*s), p y-z ∈ box t →
    ∀ i ∈ tile t z, W i (u ++ [some y]) = 1

theorem Stable.records (h : Stable p s t L W) (hl : 1 ≤ L)
    (sf : Surface F U s t n) (hw : Preserves p s t F (4*(n:ℝ)*t*U+U) W) : h.plan.Records F (4*(n:ℝ)*t*U+U) := by
  intro u y hu hm h₀ hcap d hd v
  let z := p y - d
  have hz : z ∈ box (2*s) := by
    rw [mem_box_norm,Nat.cast_mul,Nat.cast_two]
    exact (norm_sub_le _ _).trans ((add_le_add le_rfl (mem_box_norm.mp hd)).trans
      (sf.inside _ h₀))
  have hy : p y-z ∈ box t := by rwa [show p y-z = d by unfold z; abel]
  have hh : target p z (L*t) (some y) := Critical.Cut.box_subset
    (Nat.le_mul_of_pos_left _ hl) hy
  change flag W t z (u ++ some y :: v) = 1
  refine ite_eq_left ?_
  intro i hi
  rw [h z hz i hi u _ hh v]
  exact hw u y hu hm h₀ hcap z hz hy i hi

end Endpoint
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen
