module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Digital

/-! The transverse displacement is read strictly before the next
entrance. All earlier decisions are constant on the new cell and
independent of the continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open NonGaussian.Bridge (Entry Cut)
open NonGaussian.Height (enlarged enlarged_congr enlarged_nested enlarged_self
  tile tile_mono point center center_congr)
open NonGaussian.Height.Normal (Form)
open scoped Classical ENNReal

variable {I : Type} {D G : I → I → Prop} {b b' i : I} {w v u : List I}

theorem early_cons :
    Early D G b (i::w) ↔ ¬D b i ∧ (G b i ∨ Early D G b w) := by
  constructor
  · rintro ⟨p,j,t,h,hp,hj⟩
    cases p with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      exact ⟨hj.1,.inl hj.2⟩
    | cons a p =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      obtain ⟨hi,hu⟩ := List.forall_mem_cons.mp hp
      exact ⟨hi,.inr ⟨p,j,t,rfl,hu,hj⟩⟩
  rintro ⟨hi,h|⟨p,j,t,rfl,hp,hj⟩⟩
  · exact ⟨[],i,w,rfl,by simp,hi,h⟩
  exact ⟨i::p,j,t,rfl,List.forall_mem_cons.mpr ⟨hi,hp⟩,hj⟩

theorem early_at (h : D b i) :
    Early D G b (u ++ i :: w) ↔ Early D G b (u ++ [i]) := by
  induction u with
  | nil => simp only [List.nil_append,early_cons,h,not_true_eq_false,false_and]
  | cons j u ih => rw [List.cons_append,List.cons_append,early_cons,early_cons,ih]

theorem early_after (h : ∀ i ∈ u, ¬D b i ∧ ¬G b i) :
    Early D G b (u ++ v) ↔ Early D G b v := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    obtain ⟨⟨hd,hg⟩,ht⟩ := List.forall_mem_cons.mp h
    rw [List.cons_append,early_cons,and_iff_right hd,or_iff_right hg,ih ht]

variable (loc : I → Site) (K : ℝ) (A : Form) (α : ℝ)

def transverseAt (z : ℕ × ℕ) (b i : I) : Prop :=
  tile z.1 (loc i) = tile z.1 (loc b) ∧
  ((2^z.1:ℕ):ℝ)/16 ≤ ‖point (loc i) - center z.2 (loc b)‖ ∧
  -α * ((2^z.1:ℕ):ℝ) ≤ A (point (loc i) - center z.2 (loc b))

def seen (z : ℕ × ℕ) := Early (child loc K z.2) (transverseAt loc A α z)
def skip (z : ℕ × ℕ) (b : I) (w : List I) : ℝ≥0∞ :=
  if seen loc K A α z b w then 0 else 1
def miss (L : List (ℕ × ℕ)) (b : I) (w : List I) : ℝ≥0∞ :=
  if ∀ z ∈ L, ¬seen loc K A α z b w then 1 else 0

variable {loc K A α} {n : ℕ} {z : ℕ × ℕ} {L : List (ℕ × ℕ)}

theorem miss_cons : miss loc K A α (z::L) b w =
    miss loc K A α L b w * skip loc K A α z b w := by
  by_cases h : seen loc K A α z b w <;> simp [miss,skip,h]

theorem seen_congr (hb : tile n (loc b) = tile n (loc b')) (hn : n ≤ z.2)
    (hz : z.2 ≤ z.1) :
    seen loc K A α z b w ↔ seen loc K A α z b' w := by
  have h₀ := tile_mono hn hb
  unfold seen Early transverseAt child enlarged
  simp only [center_congr h₀,tile_mono hz h₀]

theorem skip_drop (hK : 2 ≤ K) (hz : z.2 ≤ z.1)
    (hb : tile z.1 (loc b) = tile z.1 (loc b'))
    (p : Entry (child loc K z.1 b')) :
    skip loc K A α z b (Cut.word p w) = skip loc K A α z b (p.val.2::w) := by
  have hh (j) (hj : j ∈ p.val.1) :
      ¬child loc K z.2 b j ∧ ¬transverseAt loc A α z b j := by
    have h₀ : ¬enlarged K z.1 (loc b) (loc j) :=
      fun h => p.property.2.1 j hj ((enlarged_congr hb).mp h)
    exact ⟨fun h => h₀ (enlarged_nested hK hz h),fun h => h₀ ((enlarged_congr h.1).mp
      (enlarged_self (by linarith only [hK]) _ _))⟩
  exact if_congr (early_after hh) rfl rfl

theorem miss_at (hK : 2 ≤ K) (hb : tile n (loc b) = tile n (loc b'))
    (hL : ∀ z ∈ L, n ≤ z.2 ∧ z.2 ≤ z.1)
    (p : Entry (child loc K n b')) :
    miss loc K A α L b (Cut.word p w) = miss loc K A α L b' (Cut.word p []) := by
  refine if_congr (forall_congr' fun z => forall_congr' fun hz => not_congr ?_) rfl rfl
  have hh := hL z hz
  have he : child loc K z.2 b' p.val.2 := enlarged_nested hK hh.1 p.property.1
  exact (seen_congr hb hh.1 hh.2).trans (early_at he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
end
