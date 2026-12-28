module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Bad
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment.Diagonal

/-! A sequence of intervals of divergent lengths. The right
endpoints need not increase monotonically, and the length may
be much smaller than the index of the right endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan

open Filter NonGaussian
open Charge (Regular)
open Scaling.Thermal.Length (X)
open IntegerCharge.Growth.History (count count_mono count_union)
open Region.Interval (Peak value criterion)
open scoped Classical

structure Run (l : ℕ) (δ η C : ℝ) where
  first : ℕ → ℕ
  last : ℕ → ℕ
  initial : ∀ r, Regular (X betaChi) (1+η) C (2^first r)
  record : ∀ r, Peak l (first r) (last r) δ
  grows : Tendsto (fun r => last r-first r) atTop atTop

variable {l : ℕ} {δ η C a : ℝ} {S : Run l δ η C}

theorem run (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (h : ¬∃ A ≥ (1:ℝ), ∀ i n : ℕ, i ≤ n → Regular (X betaChi) (1+η) C (2^i) →
      value l n ≤ A * ((2:ℝ)^(n-i))^δ * value l i) :
    Nonempty (Run l δ η C) := by
  have he (r : ℕ) : ∃ i n : ℕ, Regular (X betaChi) (1+η) C (2^i) ∧
      Peak l i n δ ∧ r ≤ n-i := by
    by_contra! hn
    exact h ⟨128^r,one_le_pow₀ (by norm_num),fun i n hi hs => criterion hl hδ hi
      (fun j _ hj => (hn i j hs hj).le)⟩
  choose i n hx hp hd using he
  exact ⟨⟨i,n,hx,hp,tendsto_atTop_mono hd tendsto_id⟩⟩

def Run.size (S : Run l δ η C) (a : ℝ) (r : ℕ) := ⌊a*((S.last r-S.first r:ℕ):ℝ)⌋₊

theorem Run.large (S : Run l δ η C) : Tendsto S.last atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.sub_le _ _) S.grows

theorem Run.long (S : Run l δ η C) (ha : 0 < a) :
    Tendsto (S.size a) atTop atTop :=
  (tendsto_nat_floor_mul_atTop a ha).comp S.grows

theorem Run.room (S : Run l δ η C) (ha : 0 ≤ a) (ha' : a ≤ 1) (r : ℕ) :
    S.first r ≤ S.last r-S.size a r := by
  have he : S.size a r ≤ S.last r-S.first r := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (Nat.floor_le (by positivity : 0 ≤ a*((S.last r-S.first r:ℕ):ℝ))).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) ha')
  have := (S.record r).le
  omega

def Rare (S : Run l δ η C) (a : ℝ) (E : Set ℕ) :=
  ∀ ζ > (0:ℝ), ∀ᶠ r : ℕ in atTop,
    (count E (S.last r-S.size a r) (S.last r):ℝ) ≤ ζ*S.size a r

variable {E F : Set ℕ}

theorem Rare.sub (h : Rare S a E) (he : F ⊆ E) : Rare S a F :=
  fun ζ hζ => (h ζ hζ).mono fun _ hv => (Nat.cast_le.mpr (count_mono he _ _)).trans hv

theorem Rare.union (h : Rare S a E) (h' : Rare S a F) : Rare S a (E ∪ F) := by
  intro ζ hζ
  filter_upwards [h _ (half_pos hζ),h' _ (half_pos hζ)] with r he hf
  refine (Nat.cast_le.mpr (count_union _ _ _ _)).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add he hf).trans_eq (by ring)

theorem Rare.shift {d : ℕ} (h : Rare S a F) (ha : 0 < a)
    (he : ∀ i ∈ E, i+d ∈ F) : Rare S a E := by
  intro ζ hζ
  have hh := (tendsto_natCast_atTop_atTop.comp (S.long ha)).const_mul_atTop (half_pos hζ)
  filter_upwards [h _ (half_pos hζ),hh.eventually_ge_atTop d] with r hu hv
  refine (Nat.cast_le.mpr (Row.Segment.shift_count he _ _ (Nat.sub_le ..))).trans ?_
  rw [Nat.cast_add]
  change (d:ℝ) ≤ ζ/2*S.size a r at hv
  exact (add_le_add hu hv).trans_eq (by ring)


theorem diagonal {A : ℕ → Set ℕ} (hm : Monotone A) (hs : ∀ m, Rare S a (A m)) :
    ∃ F : Set ℕ, Rare S a F ∧ ∀ m, ∀ᶠ v in atTop, v ∈ A m → v ∈ F := by
  choose T hT using fun m => eventually_atTop.mp (hs m (1/((m:ℝ)+1)) (by positivity))
  let H (m : ℕ) := (Finset.range (T m)).sup S.last + 1
  have hH (m r : ℕ) (hr : H m ≤ S.last r) : T m ≤ r := by
    by_contra! hh
    have hh' := Finset.le_sup (f := S.last) (Finset.mem_range.mpr hh)
    unfold H at hr
    omega
  let F := {v | ∃ m : ℕ, m ≤ v ∧ H m ≤ v ∧ v ∈ A m}
  refine ⟨F,?_,fun m => ?_⟩
  · intro ζ hζ
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hζ)
    filter_upwards [S.large.eventually_ge_atTop N,S.large.eventually_ge_atTop (H N)] with r h₀ h₁
    let W := (Finset.Iic (S.last r)).filter (fun m => H m ≤ S.last r)
    have hn : N ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr h₀,h₁⟩
    have hW : W.Nonempty := ⟨N,hn⟩
    let m := W.max' hW
    have hr : T m ≤ r := hH _ _ (Finset.mem_filter.mp (W.max'_mem hW)).2
    have hc : count F (S.last r-S.size a r) (S.last r) ≤
        count (A m) (S.last r-S.size a r) (S.last r) := by
      refine Row.Segment.count_local _ _ ?_
      rintro v hv ⟨k,hk,hh,he⟩
      have hv' : k ∈ W :=
        Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hk.trans hv.le),hh.trans hv.le⟩
      exact hm (Finset.le_max' W k hv') he
    exact (Nat.cast_le.mpr hc).trans ((hT m r hr).trans
      (mul_le_mul_of_nonneg_right (hN m (Finset.le_max' W N hn)) (Nat.cast_nonneg _)))
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (H m)] with v hv hh he
  exact ⟨m,hv,hh,he⟩

theorem avoid (A : ℕ → Set ℕ) (hs : ∀ m, Rare S a (A m)) :
    ∃ P : ℕ → Prop, Rare S a {v | ¬P v} ∧ ∀ m, ∀ᶠ v in atTop, P v → v ∉ A m := by
  let B (k : ℕ) := {v | ∃ m ≤ k, v ∈ A m}
  have hm : Monotone B := by
    rintro j k hj v ⟨m,he,hv⟩
    exact ⟨m,he.trans hj,hv⟩
  have hb (k : ℕ) : Rare S a (B k) := by
    induction k with
    | zero => simpa [B] using hs 0
    | succ k ih =>
      refine (ih.union (hs (k+1))).sub ?_
      rintro v ⟨m,hk,hv⟩
      rcases hk.eq_or_lt with rfl|h
      · exact Or.inr hv
      exact Or.inl ⟨m,by omega,hv⟩
  obtain ⟨F,hF,h⟩ := diagonal hm hb
  refine ⟨fun v => v ∉ F,hF.sub (fun _ hv => not_not.mp hv),?_⟩
  intro m
  exact (h m).mono fun _ hv hv' he => hv' (hv ⟨m,le_rfl,he⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan
end
