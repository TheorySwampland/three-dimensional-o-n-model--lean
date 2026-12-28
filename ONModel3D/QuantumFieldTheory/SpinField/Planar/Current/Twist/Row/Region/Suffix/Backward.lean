module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Bad
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Record

/-! Records with one predecessor and two successors in prescribed
distance ranges. A positive fraction remains on every suffix
ending at a record of the larger slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix

open NonGaussian.Budget (IsRecord Growth)
open IntegerCharge.Growth.History (count count_mono count_union sum_count)
open Scaling.Thermal.Length.Marked.Series (indices count_lower)
open scoped Classical

variable {x : ℕ → ℝ} {p α C : ℝ} {i j k m n J M B : ℕ} {E : Set ℕ}

def later (E : Set ℕ) (J m : ℕ) :=
  {i ∈ E | ∃ j ∈ E, i+m ≤ j ∧ j ≤ i+J*m}

def earlier (E : Set ℕ) (J m : ℕ) :=
  {j ∈ E | ∃ i ∈ E, i+m ≤ j ∧ j ≤ i+J*m}

def near (B J M : ℕ) := B*(J*M)
def far (B J M : ℕ) := 31*(J*near B J M)

def candidates (E : Set ℕ) (B J M : ℕ) :=
  later (earlier (later E J M) J (near B J M)) J (far B J M)

theorem witnesses (hj : j ∈ candidates E B J M) :
    j ∈ E ∧ ∃ i ∈ E, ∃ k ∈ E, ∃ t ∈ E,
      j+M ≤ k ∧ k ≤ j+J*M ∧
      i+near B J M ≤ j ∧ j ≤ i+J*near B J M ∧
      j+far B J M ≤ t ∧ t ≤ j+J*far B J M := by
  obtain ⟨⟨⟨hj,k,hk,hk₀,hk₁⟩,i,hi,hi₀,hi₁⟩,t,ht,ht₀,ht₁⟩ := hj
  exact ⟨hj,i,hi.1,k,hk,t,ht.1.1,hk₀,hk₁,hi₀,hi₁,ht₀,ht₁⟩

theorem discarded (E F : Set ℕ) (hJ : 1 ≤ J) (h : i ≤ n)
    (hs : ∀ u ∈ E \ F, ∀ v ∈ E \ F, u+m ≤ v → v ≤ u+J*m → False) :
    (count E i n:ℝ) ≤ count F i n + ((n:ℝ)-i)/J + m := by
  have hp := Retain.Record.packing (E \ F) m J n (n-i) hs
  rw [Nat.sub_sub_self h] at hp
  have h₀ : E ⊆ F ∪ (E \ F) := fun _ hx => or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩
  have h₁ := (count_mono h₀ i n).trans (count_union _ _ i n)
  have h₂ : (count (E \ F) i n:ℝ) ≤ ((n:ℝ)-i)/J + m := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hJ : (0:ℝ) < J)
    rw [add_mul,div_mul_cancel₀ _ (by positivity),mul_comm (m:ℝ)]
    rw [← Nat.cast_sub h]
    exact_mod_cast hp
  rw [add_assoc]
  exact (Nat.cast_le.mpr h₁).trans (by rw [Nat.cast_add]; exact add_le_add le_rfl h₂)

theorem forward (E : Set ℕ) (m : ℕ) (hJ : 1 ≤ J) (h : i ≤ n) :
    (count E i n:ℝ) ≤ count (later E J m) i n + ((n:ℝ)-i)/J + m :=
  discarded _ _ hJ h fun _ hu v hv hlo hhi => hu.2 ⟨hu.1,v,hv.1,hlo,hhi⟩

theorem backward (E : Set ℕ) (m : ℕ) (hJ : 1 ≤ J) (h : i ≤ n) :
    (count E i n:ℝ) ≤ count (earlier E J m) i n + ((n:ℝ)-i)/J + m :=
  discarded _ _ hJ h fun u hu _ hv hlo hhi => hv.2 ⟨hv.1,u,hu.1,hlo,hhi⟩


theorem records (hg : Growth x C) (hp : 0 ≤ p) (hα : 0 < α)
    (hn : IsRecord x (p+α) n) (hi : i ≤ n) :
    α/(2+C) * ((n:ℝ)-i) ≤ (count (indices x p) i n:ℝ) + 1 := by
  let E := indices x p
  have h₀ := count_lower hg hp hα (M := 0) (fun j hj => by rw [add_zero]; exact hn j hj)
    hi (le_refl n)
  rw [sub_zero,sub_self,add_zero] at h₀
  have hc : count E n (n+1) ≤ 1 := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  have h₁ : count E (i+1) (n+1) ≤ count E i n + 1 := by
    have ha := sum_count E (Nat.le_succ i) (Nat.succ_le_succ hi)
    have hb := sum_count E hi (Nat.le_succ n)
    change count E i (i+1) + count E (i+1) (n+1) = count E i (n+1) at ha
    change count E i n + count E n (n+1) = count E i (n+1) at hb
    omega
  have hC := hg.nonneg
  rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity)]
  exact h₀.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) (by positivity))

theorem dense (hg : Growth x C) (hp : 0 ≤ p) (hα : 0 < α) :
    ∃ γ > (0:ℝ), ∃ J : ℕ, 1 ≤ J ∧ ∀ B M : ℕ, ∃ D : ℝ,
    ∀ n, IsRecord x (p+α) n → ∀ i ≤ n,
      γ * ((n:ℝ)-i) ≤ (count (candidates (indices x p) B J M) i n:ℝ) + D := by
  let γ := (α/(2+C))/2
  have hC := hg.nonneg
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (3/γ)
  let J := k+1
  have hJ : 1 ≤ J := by omega
  have h₀ : (3:ℝ)/J ≤ γ := by
    rw [div_le_iff₀ (by positivity)]
    exact (div_le_iff₀' hγ).mp (hk.le.trans (Nat.cast_le.mpr (Nat.le_succ _)))
  refine ⟨γ,hγ,J,hJ,fun B M =>
    ⟨1+M+(near B J M:ℝ)+far B J M,fun n hn i hi => ?_⟩⟩
  let E := indices x p
  let A := later E J M
  let G := earlier A J (near B J M)
  have hl : 2*γ*((n:ℝ)-i) ≤ count E i n + (1:ℝ) := by
    simpa only [γ,two_mul,add_halves] using records hg hp hα hn hi
  have h₁ : 3*(((n:ℝ)-i)/J) ≤ γ*((n:ℝ)-i) :=
    (show _ = 3/(J:ℝ)*((n:ℝ)-i) by ring).le.trans
      (mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr (Nat.cast_le.mpr hi)))
  have h₂ : (count E i n:ℝ) ≤ count A i n + ((n:ℝ)-i)/J + M :=
    forward E M hJ hi
  have h₃ : (count A i n:ℝ) ≤ count G i n + ((n:ℝ)-i)/J + near B J M :=
    backward A _ hJ hi
  have h₄ := forward G (far B J M) hJ hi
  change γ*((n:ℝ)-i) ≤ (count (later G J (far B J M)) i n:ℝ) + _
  linarith only [hl,h₁,h₂,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix
end

/-! Each backward step pays for every admissible starting index
between two successive choices. If the descent stops on a bounded
term, the same estimate covers the final, possibly long, gap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix

open Filter
open IntegerCharge.Growth.History (count sum_count)
open scoped Classical

variable {E H : Set ℕ} {i j n W : ℕ}
    {a : ℕ → ℝ} {K θ κ p γ : ℝ}

theorem last_count (h : ∀ j ∈ E, j+W ≤ n → j ≤ i) :
    count E i n ≤ W+1 := by
  have hs : (Finset.Ico i n).filter (· ∈ E) ⊆ insert i (Finset.Ico (n-W) n) := by
    intro j hj
    obtain ⟨hu,hj'⟩ := Finset.mem_filter.mp hj
    obtain ⟨hij,hjn⟩ := Finset.mem_Ico.mp hu
    rw [Finset.mem_insert,Finset.mem_Ico]
    have hh := h j hj'
    omega
  refine (Finset.card_le_card hs).trans ((Finset.card_insert_le ..).trans ?_)
  rw [Nat.card_Ico]
  omega

theorem trace (hW : 1 ≤ W) (hp : 0 ≤ p)
    (h₀ : ∀ n, a n ≤ K + θ*n)
    (hs : ∀ j ∈ E, ∀ n, j+W ≤ n →
      a n ≤ max K (a j - p*((W:ℝ)+1)) + θ*((n:ℝ)-j))
    (n : ℕ) :
    ∃ i ≤ n, a n + p*count E i n ≤ K + p*((W:ℝ)+1) + θ*((n:ℝ)-i) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let S := (Finset.range (n+1)).filter (fun j => j ∈ E ∧ j+W ≤ n)
    have hm (j : ℕ) (hj : j ∈ E) (he : j+W ≤ n) : j ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hj,he⟩
    by_cases h : S.Nonempty
    · let j := S.max' h
      have hj := (Finset.mem_filter.mp (S.max'_mem h)).2
      change j ∈ E ∧ j+W ≤ n at hj
      have h₁ : j < n := by omega
      have hc : (count E j n:ℝ) ≤ (W:ℝ)+1 := by
        exact_mod_cast last_count (i := j) fun k hk he => Finset.le_max' S k (hm k hk he)
      have hp' := mul_le_mul_of_nonneg_left hc hp
      have ht := hs j hj.1 n hj.2
      rw [← max_add_add_right,le_max_iff] at ht
      rcases ht with ht|ht
      · exact ⟨j,h₁.le,by linarith only [ht,hp']⟩
      obtain ⟨i,hi,ht'⟩ := ih j h₁
      refine ⟨i,hi.trans h₁.le,?_⟩
      rw [← sum_count E hi h₁.le,Nat.cast_add]
      linarith only [ht,ht',hp']
    refine ⟨0,Nat.zero_le _,?_⟩
    have hc : (count E 0 n:ℝ) ≤ (W:ℝ)+1 := by
      exact_mod_cast last_count (i := 0) fun k hk he => (h ⟨k,hm k hk he⟩).elim
    rw [Nat.cast_zero,sub_zero]
    linarith only [h₀ n,mul_le_mul_of_nonneg_left hc hp]


theorem charge (hW : 1 ≤ W) (hκ : 0 < κ) :
    ∃ p > (0:ℝ), ∀ C : ℝ, ∀ᶠ M : ℕ in atTop,
      p*((↑(W*M:ℕ):ℝ)+1) + C ≤ κ*M := by
  have hw : 0 < (W:ℝ) := Nat.cast_pos.mpr hW
  let p := κ/2/(W:ℝ)
  have h₀ : p*W = κ/2 := div_mul_cancel₀ _ hw.ne'
  refine ⟨p,by unfold p; positivity,fun C => ?_⟩
  have ht := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).const_mul_atTop (half_pos hκ)
  filter_upwards [ht.eventually_ge_atTop (p+C)] with M hM
  rw [Nat.cast_mul,mul_add,← mul_assoc,h₀,mul_one]
  linarith only [hM]

theorem accumulate (hγ : 0 < γ) (hκ : 0 < κ) (hW : 1 ≤ W)
    (R : ℕ → Prop) (G : ℕ → Set ℕ)
    (hd : ∀ M, ∃ D : ℝ, ∀ n, R n → ∀ i ≤ n,
      γ*((n:ℝ)-i) ≤ (count (G M) i n:ℝ)+D)
    (h₀ : 0 ∈ H)
    (hg : ∀ θ > (0:ℝ), ∃ C : ℝ, ∀ z ∈ H, ∀ n ≥ z,
      a n ≤ a z + C + θ*((n:ℝ)-z))
    (hs : ∀ᶠ M : ℕ in atTop, ∃ A : ℝ, ∀ᶠ j : ℕ in atTop, j ∈ G M →
      ∃ z ∈ H, j ≤ z ∧ z ≤ j+W*M ∧ a z ≤ max A (a j - κ*M)) :
    ∃ U : ℝ, ∀ n, R n → a n ≤ U := by
  obtain ⟨p,hp,hpay⟩ := charge hW hκ
  let θ := p*γ
  have hθ : 0 < θ := mul_pos hp hγ
  obtain ⟨C,hC⟩ := hg θ hθ
  obtain ⟨M,hM,hcost,A,hA⟩ := ((eventually_ge_atTop 1).and ((hpay C).and hs)).exists
  obtain ⟨D,hD⟩ := hd M
  obtain ⟨m,hm⟩ := eventually_atTop.mp hA
  let K := max (a 0+C+θ*m) (A+C)
  let t := W*M
  have ht : 1 ≤ t := Nat.mul_pos hW hM
  have hb (n : ℕ) : a n ≤ a 0 + C + θ*n := by
    simpa only [Nat.cast_zero,sub_zero] using hC _ h₀ n (Nat.zero_le _)
  have hx (n : ℕ) : a n ≤ K + θ*n := (hb n).trans (add_le_add
    ((le_add_of_nonneg_right (by positivity)).trans (le_max_left ..)) le_rfl)
  have hy (j) (hj : j ∈ G M) (n) (hn : j+t ≤ n) :
      a n ≤ max K (a j - p*((t:ℝ)+1)) + θ*((n:ℝ)-j) := by
    by_cases he : m ≤ j
    · obtain ⟨z,hz,hjz,hz',ht'⟩ := hm j he hj
      have hw : z ≤ n := hz'.trans hn
      refine (hC _ hz n hw).trans (add_le_add ?_
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr hjz) _) hθ.le))
      refine (add_le_add ht' le_rfl).trans ?_
      rw [← max_add_add_right]
      refine max_le_max (le_max_right ..) ?_
      change p*((t:ℝ)+1)+C ≤ κ*M at hcost
      linarith only [hcost]
    refine (hb n).trans (le_trans ?_ (add_le_add
      ((le_max_left (a 0+C+θ*m) (A+C)).trans (le_max_left ..)) le_rfl))
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge he)) hθ.le]
  refine ⟨K + p*((t:ℝ)+1) + p*D,fun n hn => ?_⟩
  obtain ⟨i,hi,he⟩ := trace ht hp.le hx hy n
  unfold θ at he
  linarith only [he,mul_le_mul_of_nonneg_left (hD n hn i hi) hp.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix
