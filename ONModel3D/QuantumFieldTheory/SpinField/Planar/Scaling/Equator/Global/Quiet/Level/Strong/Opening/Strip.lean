module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Actual.Screened
import Mathlib.Tactic.Linarith

/-! A strip around a transverse cut. Its central part is separated
from the exterior. At each end a displayed region separates it from
the remaining sites, including those on the cut itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening

open Set

variable {d f : ℂ → ℝ} {K b w h : ℝ} {P : Set ℂ}

def rest (d f : ℂ → ℝ) (w : ℝ) := {z | 0 < d z ∧ w < f z}

def unread (d f : ℂ → ℝ) (b w h : ℝ) :=
  {z | 0 < d z ∧ (f z < w ∨ h < f z ∨ 8*b < d z)}

def exterior (D : Set ℂ) := (closure D)ᶜ

theorem rest_open (hd : Continuous d) (hf : Continuous f) (w : ℝ) :
    IsOpen (rest d f w) :=
  (isOpen_lt continuous_const hd).inter (isOpen_lt continuous_const hf)

theorem unread_open (hd : Continuous d) (hf : Continuous f) (b w h : ℝ) :
    IsOpen (unread d f b w h) :=
  (isOpen_lt continuous_const hd).inter ((isOpen_lt hf continuous_const).union
    ((isOpen_lt continuous_const hf).union (isOpen_lt continuous_const hd)))

theorem exterior_open (D : Set ℂ) : IsOpen (exterior D) := isClosed_closure.isOpen_compl

structure Strip (P : Set ℂ) (d f : ℂ → ℝ) (K b w h : ℝ) : Prop where
  depth : LipschitzWith 1 d
  width : LipschitzWith 1 f
  regular : ∀ z, f z ≤ w → z ∈ closure {u | f u < w}
  gap : w + 2*b ≤ h
  pos : 0 < b
  inside : ∀ z ∈ P, 0 < d z
  away : ∀ z ∈ P, h < f z
  bound : ∀ z, 0 ≤ d z → f z ≤ w → ‖z‖ ≤ K

private theorem boundary {S T : Set ℂ} {x : ℂ} (ho : IsOpen S) (hx : x ∈ S)
    (ht : x ∈ closure T) : x ∈ closure (S ∩ T) := by
  apply mem_closure_iff.mpr
  intro U hu hU
  obtain ⟨y,⟨hy,hS⟩,hT⟩ := mem_closure_iff.mp ht _ (hu.inter ho) ⟨hU,hx⟩
  exact ⟨y,hy,hS,hT⟩

theorem below_cut (hf : Continuous f) {x : ℂ} (hx : f x < w) :
    x ∈ exterior (rest d f w) := by
  have hs : closure (rest d f w) ⊆ {z | w ≤ f z} :=
    closure_minimal (fun _ hz => hz.2.le) (isClosed_le continuous_const hf)
  exact fun h => hx.not_ge (hs h)

theorem away_read (s : Strip P d f K b w h) {x : ℂ} (hx : x ∈ P) :
    x ∉ exterior (unread d f b w h) :=
  fun he => he (subset_closure ⟨s.inside _ hx,Or.inr (Or.inl (s.away _ hx))⟩)

theorem lip_sub (hf : LipschitzWith 1 f) (x y : ℂ) : f x - f y ≤ dist x y := by
  have hh := hf.dist_le_mul x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at hh
  exact (le_abs_self _).trans hh

theorem Strip.aperture (s : Strip P d f K b w h) :
    ∃ X Z W₀ W₁, Aperture K b P X Z W₀ W₁ ∧
      exterior (rest d f w) ⊆ X ∪ W₁ ∪ W₀ ∧
      X ∪ W₁ ∪ W₀ ⊆ closure (exterior (rest d f w)) ∧
      X ∪ Z = exterior (unread d f b w h) := by
  let B := exterior (rest d f w)
  let C := exterior (unread d f b w h)
  let Q := B ∪ {z | f z ≤ w}
  let X := Q ∩ C
  let Z := C \ Q
  let W₀ := (Q \ C) ∩ {z | d z ≤ 4*b}
  let W₁ := (Q \ C) ∩ {z | 4*b < d z}
  have hd := s.depth.continuous
  have hf := s.width.continuous
  have hs : w < h := by linarith only [s.gap,s.pos]
  have hQ : X ∪ W₁ ∪ W₀ = Q := by
    ext z
    constructor
    · rintro ((hz|hz)|hz)
      · exact hz.1
      · exact hz.1.1
      exact hz.1.1
    intro hz
    by_cases hc : z ∈ C
    · exact Or.inl (Or.inl ⟨hz,hc⟩)
    rcases le_or_gt (d z) (4*b) with he | he
    · exact Or.inr ⟨⟨hz,hc⟩,he⟩
    exact Or.inl (Or.inr ⟨⟨hz,hc⟩,he⟩)
  have hC : X ∪ Z = C := by
    ext z
    simp only [X,Z,mem_union,mem_inter_iff,mem_sdiff]
    tauto
  have hdQ : Q ⊆ closure B := by
    rintro x (hx|hx)
    · exact subset_closure hx
    exact closure_mono (show {z | f z < w} ⊆ B from fun _ hz => below_cut hf hz)
      (s.regular x hx)
  have ha : Disjoint P Q := by
    refine Set.disjoint_left.mpr fun x hx hq => ?_
    have h' := hs.trans (s.away x hx)
    rcases hq with hq|hq
    · exact hq (subset_closure ⟨s.inside x hx,h'⟩)
    exact h'.not_ge hq
  have hx : ∀ y ∈ X, d y ≤ 0 := by
    rintro y ⟨hy,hc⟩
    by_contra! hp
    by_cases hy' : f y ≤ w
    · apply hc
      have hb := boundary (S := {z | 0 < d z}) (isOpen_lt continuous_const hd) hp
        (s.regular y hy')
      have he : {z | 0 < d z} ∩ {z | f z < w} ⊆ unread d f b w h :=
        fun _ hz => ⟨hz.1,Or.inl hz.2⟩
      exact closure_mono he hb
    rcases hy with hy|hy
    · exact hy (subset_closure ⟨hp,lt_of_not_ge hy'⟩)
    exact hy' hy
  have hw : ∀ x ∈ Q \ C, 0 ≤ d x ∧ f x ≤ w := by
    rintro x ⟨hq,hc⟩
    have hu : x ∈ closure (unread d f b w h) := Classical.byContradiction hc
    have hv : x ∈ closure {z | 0 < d z} :=
      closure_mono (show unread d f b w h ⊆ {z | 0 < d z} from fun _ hz => hz.1) hu
    have hc' : closure {z | 0 < d z} ⊆ {z | 0 ≤ d z} :=
      closure_minimal (fun z hz => (show 0 < d z from hz).le) (isClosed_le continuous_const hd)
    refine ⟨hc' hv,?_⟩
    rcases hq with hq|hq
    · by_contra! hs'
      have hb := boundary (S := {z | w < f z}) (isOpen_lt continuous_const hf) hs' hv
      have he : {z | w < f z} ∩ {z | 0 < d z} ⊆ rest d f w := fun _ hz => ⟨hz.2,hz.1⟩
      exact hq (closure_mono he hb)
    exact hq
  refine ⟨X,Z,W₀,W₁,?_,by rw [hQ]; exact Set.subset_union_left,?_,hC⟩
  · constructor
    · exact Set.disjoint_left.mpr fun _ hp hz => away_read s hp hz.1
    · rw [hQ]
      exact Set.disjoint_left.mpr fun _ hp hz => hz.2 hp
    · rw [hQ]
      exact ha
    · exact Set.disjoint_left.mpr fun _ hX hy => hy.1.2 hX.2
    · refine Set.disjoint_left.mpr ?_
      rintro x (hX|hy) hz
      · exact hz.1.2 hX.2
      exact (show 4*b < d x from hy.2).not_ge hz.2
    · rw [hQ]
      refine ⟨fun x h₀ => s.bound x (hw _ h₀.1).1 (hw _ h₀.1).2,?_⟩
      intro x h₀ y hy
      have hq : y ∉ Q := fun hq => hy (Or.inr hq)
      have hc : y ∈ closure (unread d f b w h) :=
        Classical.byContradiction (fun h' => hy (Or.inl ⟨h',hq⟩))
      have hm : closure (unread d f b w h) ⊆
          {u | f u ≤ w} ∪ ({u | h ≤ f u} ∪ {u | 8*b ≤ d u}) := by
        refine closure_minimal ?_ ((isClosed_le hf continuous_const).union
          ((isClosed_le continuous_const hf).union (isClosed_le continuous_const hd)))
        rintro u ⟨_,hu|hu|hu⟩
        · exact Or.inl hu.le
        · exact Or.inr (Or.inl hu.le)
        exact Or.inr (Or.inr hu.le)
      rcases hm hc with ht|ht|ht
      · exact (hq (Or.inr ht)).elim
      · rw [dist_comm]
        linarith only [lip_sub s.width y x,s.gap,(hw _ h₀.1).2,show h ≤ f y from ht]
      rw [dist_comm]
      linarith only [lip_sub s.depth y x,show d x ≤ 4*b from h₀.2,
        show 8*b ≤ d y from ht,s.pos]
    refine ⟨fun x h₁ => s.bound x (hw _ h₁.1).1 (hw _ h₁.1).2,?_⟩
    rintro x h₁ y (hy|hy)
    · linarith only [lip_sub s.depth x y,hx y hy,show 4*b < d x from h₁.2,s.pos]
    rw [dist_comm]
    linarith only [lip_sub s.width y x,s.gap,(hw _ h₁.1).2,s.away _ hy]
  rw [hQ]
  exact hdQ

theorem read_bounds {z : ℂ}
    (hz : z ∈ exterior (unread d f b w h)) (hp : 0 < d z) : f z ≤ h ∧ d z ≤ 8*b := by
  constructor
  · exact le_of_not_gt fun hu => hz (subset_closure ⟨hp,Or.inr (Or.inl hu)⟩)
  exact le_of_not_gt fun hu => hz (subset_closure ⟨hp,Or.inr (Or.inr hu)⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening
end
