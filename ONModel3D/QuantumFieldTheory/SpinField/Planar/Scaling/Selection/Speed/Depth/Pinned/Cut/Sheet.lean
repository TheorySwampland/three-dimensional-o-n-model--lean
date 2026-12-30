module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Cut.Frame
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The second lateral difference of the information between the sheet and
the faces of a box is small on lateral averages. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {s : ℕ} {t j : Fin 3} {a b τ c d : ℤ} {K K' L L' : Finset Site}

theorem low_union (j : Fin 3) (d : ℤ) (K L : Finset Site) : low j d (K ∪ L) = low j d K ∪ low j d L := filter_union ..

theorem high_union (j : Fin 3) (c : ℤ) (K L : Finset Site) : high j c (K ∪ L) = high j c K ∪ high j c L := filter_union ..

theorem Stretch.union (h : Stretch j s c d K K') (h' : Stretch j s c d L L') : Stretch j s c d (K ∪ L) (K' ∪ L') := by
  refine ⟨?_,?_⟩
  · rw [low_union,low_union,h.lower,h'.lower]
  · rw [high_union,high_union,h.upper,h'.upper,move,move,move,map_union]

private theorem shifted (t : Fin 3) (s : ℤ) (x : Site) :
    let v : Site := Pi.single (t+1) s
    let w : Site := Pi.single (t+2) s
    ((x-v) t = x t ∧ (x-v) (t+1) = x (t+1) - s ∧ (x-v) (t+2) = x (t+2)) ∧
      (x-w) t = x t ∧ (x-w) (t+1) = x (t+1) ∧ (x-w) (t+2) = x (t+2) - s := by
  fin_cases t <;> simp

private theorem mem_shift {v x : Site} : x ∈ move v K ↔ x-v ∈ K := by
  rw [← mem_move v (x-v),add_sub_cancel]

private theorem extent_true (s : ℕ) : extent s true = 2*s := rfl
private theorem extent_false (s : ℕ) : extent s false = s := rfl

theorem wall_first (hab : a ≤ b) (hc : 0 < c) (hd : d < s) (v : Bool) :
    Stretch (t+1) s c d (wall t s a b false v) (wall t s a b true v) := by
  refine ⟨?_,?_⟩ <;> ext x
  · simp only [mem_low,mem_wall hab,extent_true,extent_false]
    omega
  · obtain ⟨⟨h₀,h₁,h₂⟩,_⟩ := shifted t s x
    simp only [mem_high,mem_shift,mem_wall hab,extent_true,extent_false,h₀,h₁,h₂]
    omega

theorem wall_second (hab : a ≤ b) (hc : 0 < c) (hd : d < s) (u : Bool) :
    Stretch (t+2) s c d (wall t s a b u false) (wall t s a b u true) := by
  refine ⟨?_,?_⟩ <;> ext x
  · simp only [mem_low,mem_wall hab,extent_true,extent_false]
    omega
  · obtain ⟨_,h₀,h₁,h₂⟩ := shifted t s x
    simp only [mem_high,mem_shift,mem_wall hab,extent_true,extent_false,h₀,h₁,h₂]
    omega

theorem sheet_first (hc : 0 < c) (hd : d < s) (v : Bool) :
    Stretch (t+1) s c d (sheet t s τ false v) (sheet t s τ true v) := by
  refine ⟨?_,?_⟩ <;> ext x
  · simp only [mem_low,mem_sheet,extent_true,extent_false]
    omega
  · obtain ⟨⟨h₀,h₁,h₂⟩,_⟩ := shifted t s x
    simp only [mem_high,mem_shift,mem_sheet,extent_true,extent_false,h₀,h₁,h₂]
    omega

theorem sheet_second (hc : 0 < c) (hd : d < s) (u : Bool) :
    Stretch (t+2) s c d (sheet t s τ u false) (sheet t s τ u true) := by
  refine ⟨?_,?_⟩ <;> ext x
  · simp only [mem_low,mem_sheet,extent_true,extent_false]
    omega
  · obtain ⟨_,h₀,h₁,h₂⟩ := shifted t s x
    simp only [mem_high,mem_shift,mem_sheet,extent_true,extent_false,h₀,h₁,h₂]
    omega

/-- Second difference in the two lateral widths. -/
@[expose] def second {G : Type*} [AddCommGroup G] (e : Bool → Bool → G) : G :=
  e true true - e false true - e true false + e false false

/-- Information between the sheet and the faces. -/
@[expose] noncomputable def link (ν : ProbabilityMeasure Ω) (t : Fin 3) (s : ℕ) (a τ b : ℤ) (u v : Bool) : C(Ω,ℝ) :=
  loglaw ν (wall t s a b u v ∪ sheet t s τ u v) - loglaw ν (wall t s a b u v) - loglaw ν (sheet t s τ u v)

private theorem in_box {N : ℕ} (hs : 1 ≤ s) (ha : -((N*s : ℕ):ℤ) ≤ a) (hb : b ≤ (N*s : ℕ)) {x : Site}
    (h₀ : a ≤ x t ∧ x t ≤ b) {u v : Bool} (h₁ : 0 ≤ x (t+1) ∧ x (t+1) ≤ extent s u) (h₂ : 0 ≤ x (t+2) ∧ x (t+2) ≤ extent s v) :
    x ∈ box ((N+2)*s) := by
  have h₃ := extent_pos hs u
  have h₄ := extent_pos hs v
  have h₅ : ((N+2)*s : ℕ) = N*s+2*s := by ring
  rw [mem_box_iff,forall_axis t,h₅]
  push_cast at ha hb ⊢
  have : (0:ℤ) ≤ N*s := by positivity
  omega

theorem link_small (hν : IsFreeBoundaryState betaChi ν) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ (t : Fin 3) (a b τ : ℤ), -((N*s : ℕ):ℤ) ≤ a → b ≤ (N*s : ℕ) → a+s ≤ τ → τ+s ≤ b →
      Small ν t s C (second (link ν t s a τ b)) := by
  obtain ⟨C,hC,h⟩ := second_small hν (show 1 ≤ N+2 by omega)
  obtain ⟨D,hD,h'⟩ := middle_small hν (show 1 ≤ N+2 by omega)
  refine ⟨C+C+C+(D+D+D+D),by positivity,?_⟩
  filter_upwards [h,h',eventually_ge_atTop 12] with s hs hs' hs₁ t a b τ ha hb h₁ h₂
  let c : ℤ := (s/3 : ℕ)
  let d : ℤ := (s/3 : ℕ)+(s/4 : ℕ)
  have hc : 0 < c := by omega
  have hd : d < s := by omega
  have hab : a ≤ b := by omega
  let F₁ (u v : Bool) := wall t s a b u v
  let F₂ (u v : Bool) := sheet t s τ u v
  have q₁ (u v : Bool) : F₁ u v ⊆ box ((N+2)*s) := fun x hx => by
    have := (mem_wall hab u v).mp hx
    exact in_box (by omega) ha hb this.1 this.2.1 this.2.2.1
  have q₂ (u v : Bool) : F₂ u v ⊆ box ((N+2)*s) := fun x hx => by
    obtain ⟨h₀,h₃,h₄⟩ := (mem_sheet u v).mp hx
    exact in_box (t := t) (a := a) (b := b) (by omega) ha hb (by omega) (u := u) (by omega) (v := v) (by omega)
  have p₀ := hs (fun u v => F₁ u v ∪ F₂ u v) c d t (fun v => (wall_first hab hc hd v).union (sheet_first hc hd v))
    (fun u => (wall_second hab hc hd u).union (sheet_second hc hd u))
    (fun u v => ((boxes_wall ..).union (boxes_tile ..)).mono (by norm_num)) (fun u v => union_subset (q₁ u v) (q₂ u v)) le_rfl
  have p₁ := hs F₁ c d t (wall_first hab hc hd) (wall_second hab hc hd) (fun u v => (boxes_wall ..).mono (by norm_num)) q₁ le_rfl
  have p₂ := hs F₂ c d t (sheet_first hc hd) (sheet_second hc hd) (fun u v => (boxes_tile ..).mono (by norm_num)) q₂ le_rfl
  let W (u v : Bool) (K : Finset Site) := middle (t+2) s c d v (middle (t+1) s c d u K)
  have hW (u v : Bool) (K L : Finset Site) : W u v (K ∪ L) = W u v K ∪ W u v L := by
    simp only [W,middle,low_union,high_union]
  have hsub (u v : Bool) (K : Finset Site) : W u v K ⊆ K := (middle_subset ..).trans (middle_subset ..)
  have m (u v : Bool) : Small ν t s D (loglaw ν (W u v (F₁ true true ∪ F₂ true true)) - loglaw ν (W u v (F₁ true true)) -
      loglaw ν (W u v (F₂ true true))) := by
    rw [hW]
    refine hs' _ _ t a b τ (((boxes_wall ..).mono (by norm_num)).middle .. |>.middle ..) (((boxes_tile ..).mono (by norm_num)).middle .. |>.middle ..)
      ((hsub ..).trans (q₁ ..)) ((hsub ..).trans (q₂ ..)) (fun x hx => ((mem_sheet ..).mp (hsub _ _ _ hx)).1) (fun x hx => ?_) h₁ h₂
    have hw := (mem_wall hab true true).mp (hsub _ _ _ hx)
    simp only [W,middle,mem_low,mem_high] at hx
    have hu : c ≤ if u then c else c+s := by split <;> omega
    have hv : c ≤ if v then c else c+s := by split <;> omega
    simp only [extent_true] at hw
    omega
  refine Eq.mp (congrArg (Small ν t s _) ?_) (((p₀.sub p₁).sub p₂).add (((m true true).sub (m true false)).sub (m false true) |>.add (m false false)))
  simp only [second,link,F₁,F₂,W]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
