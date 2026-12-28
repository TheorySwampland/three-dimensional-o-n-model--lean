module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Entrance
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Result

/-! A straight line perpendicular to the prescribed differential.
The endpoints are separated by one quarter of the cell scale.
Rounding each center to a lattice site costs at most two units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open NonGaussian.Height (point Inside)
open NonGaussian.Height.Wave (Space abs_coord_le)
open NonGaussian.Height.Normal (Form)
open NonGaussian.Bridge.Prediction (region mem_region)

theorem perpendicular (A : Form) : ∃ v : Space, ‖v‖ = 1 ∧ A v = 0 := by
  have h : ¬ Function.Injective A.toLinearMap := by
    intro hi
    have hd := LinearMap.finrank_le_finrank_of_injective hi
    simp [Space,finrank_euclideanSpace] at hd
  unfold Function.Injective at h
  push Not at h
  obtain ⟨x,y,he,hn⟩ := h
  have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  refine ⟨‖x-y‖⁻¹ • (x-y),?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  change A x = A y at he
  rw [map_smul,map_sub,he,sub_self,smul_zero]

def snap (x : Space) : Site := fun i => ⌊x i⌋

theorem snap_near (x : Space) : ‖point (snap x) - x‖ ≤ 2 := by
  have h : Inside x 1 (point (snap x)) := by
    intro i
    change |(⌊x i⌋:ℝ) - x i| ≤ 1
    rw [abs_le]
    constructor <;> linarith only [Int.floor_le (x i),Int.lt_floor_add_one (x i)]
  simpa only [mul_one] using h.norm_sub

variable {x y : Site} {m n r : ℕ} {A : Form} {c v : Space} {s : ℝ}

theorem near (h : x ∈ region y r) : ‖point x - point y‖ ≤ 2 * r := by
  have hv := mem_region.mp h
  have he : Inside (point y) (r:ℝ) (point x) := by
    intro i
    have h₀ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hv i)
    change |(x i:ℝ) - y i| ≤ r
    rw [abs_le]
    exact_mod_cast h₀
  exact he.norm_sub

def axis (c v : Space) (s : ℝ) (n j : ℕ) :=
  c + ((j / (n:ℝ) - 1/2)*(s/4)) • v

def node (c v : Space) (s : ℝ) (n j : ℕ) := snap (axis c v s n j)

theorem transverse (he : A v = 0) (c : Space) (s : ℝ) (n j : ℕ) :
    A (axis c v s n j - c) = 0 := by
  rw [axis,add_sub_cancel_left,map_smul,he,smul_zero]

theorem line_inside (hv : ‖v‖ = 1) (hs : 0 ≤ s) (hn : 1 ≤ n)
    (c : Space) (hj : m ≤ n) : ‖axis c v s n m - c‖ ≤ s/8 := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₀ : (m:ℝ)/n ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr hj)
  have h₁ : 0 ≤ (m:ℝ)/n := by positivity
  have h₂ : |(m:ℝ)/n - 1/2| ≤ 1/2 := abs_le.mpr (by constructor <;> linarith)
  rw [axis,add_sub_cancel_left,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (show 0 ≤ s/4 by positivity)]
  exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (by ring)

theorem span (hv : ‖v‖ = 1) (hs : 0 ≤ s) (hn : 1 ≤ n) (c : Space) :
    ‖axis c v s n n - axis c v s n 0‖ = s/4 := by
  have h₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [axis,axis,add_sub_add_left_eq_sub,← sub_smul,norm_smul,hv,mul_one,
    div_self h₀.ne',Nat.cast_zero,zero_div]
  rw [show (1-1/2)*(s/4) - (0-1/2)*(s/4) = s/4 by ring,Real.norm_of_nonneg (by positivity)]

theorem step (hv : ‖v‖ = 1) (hs : 0 ≤ s) (hn : 1 ≤ n) (hr : 8 ≤ r)
    (hR : s ≤ 2*n*(r:ℝ)) (c : Space) (m : ℕ) :
    node c v s n (m+1) ∈ region (node c v s n m) r := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₀ : ‖axis c v s n (m+1) - axis c v s n m‖ ≤ (r:ℝ)/2 := by
    rw [axis,axis,add_sub_add_left_eq_sub,← sub_smul,norm_smul,hv,mul_one,Nat.cast_add,
      Nat.cast_one,show (((m:ℝ)+1)/n-1/2)*(s/4) - ((m:ℝ)/n-1/2)*(s/4) = s/(4*n) by ring,
      Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith only [hR]
  have h₁ := snap_near (axis c v s n (m+1))
  have h₂ := snap_near (axis c v s n m)
  have h₃ : ‖point (node c v s n (m+1)) - point (node c v s n m)‖ ≤ r := by
    let x := axis c v s n (m+1)
    let y := axis c v s n m
    change ‖point (snap x) - point (snap y)‖ ≤ _
    have hz : (8:ℝ) ≤ r := by exact_mod_cast hr
    rw [norm_sub_rev] at h₂
    exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
      ((add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ y _).trans
        (add_le_add h₀ h₂))).trans (by linarith only [hz]))
  rw [mem_region]
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have he := abs_le.mp ((abs_coord_le _ i).trans h₃)
  change -(r:ℝ) ≤ ((node c v s n (m+1) i):ℝ) - node c v s n m i ∧
    ((node c v s n (m+1) i):ℝ) - node c v s n m i ≤ r at he
  exact_mod_cast he

def strip (c : Space) (A : Form) (α s : ℝ) (x : Site) : Prop :=
  ‖point x-c‖ ≤ s/4 ∧ |A (point x-c)| ≤ α*s/4

variable {α : ℝ}

theorem near_axis (hr : 8 ≤ r) (hB : 1 ≤ m)
    {j : ℕ} (hx : x ∈ region (node c v s n j) (m*r)) :
    ‖point x - axis c v s n j‖ ≤ 3 * m * (r:ℝ) := by
  have h₀ : 8 ≤ m*r := hr.trans (Nat.le_mul_of_pos_left _ hB)
  have h₁ : (8:ℝ) ≤ m*r := by exact_mod_cast h₀
  refine (norm_sub_le_norm_sub_add_norm_sub _ (point (node c v s n j)) _).trans ?_
  refine (add_le_add (near hx) (snap_near _)).trans ?_
  push_cast
  linarith only [h₁]

theorem strip_of_close (hA : ‖A‖ ≤ 1) (he : A v = 0) (hv : ‖v‖ = 1)
    (hs : 0 ≤ s) (hn : 1 ≤ n) (hj : m ≤ n)
    (hx : ‖point x - axis c v s n m‖ ≤ s/8)
    (hy : ‖point x - axis c v s n m‖ ≤ α*s/4) : strip c A α s x := by
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ (axis c v s n m) _).trans
    ((add_le_add hx (line_inside hv hs hn c hj)).trans_eq (by ring)),?_⟩
  have hh := A.le_opNorm (point x - axis c v s n m)
  have hz := transverse he c s n m
  rw [map_sub] at hz
  rw [Real.norm_eq_abs,map_sub,sub_eq_zero.mp hz] at hh
  rw [map_sub]
  exact hh.trans ((mul_le_of_le_one_left (norm_nonneg _) hA).trans hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
end

/-! A narrow strip around a transverse line. At the instant of
entry one of the two end boxes is distant. Every point in that
box has a protected child and can certify the same earlier visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open NonGaussian.Height (point Inside center center_near enlarged)
open NonGaussian.Height.Wave (Space)
open NonGaussian.Height.Normal (Form)
open NonGaussian.Bridge.Prediction (region)

structure Room (α K : ℝ) (s k B n r : ℕ) : Prop where
  count : 1 ≤ n
  size : 8 ≤ r
  width : 2 ≤ B
  amp : 2 ≤ K
  steps : (s:ℝ) ≤ 2*n*(r:ℝ)
  thin : 64*B*r ≤ s
  flat : 64*(B:ℝ)*r ≤ α*s
  small : 2*(K+1)*(2:ℝ)^k ≤ r

variable {α K : ℝ} {s k B n r j : ℕ} {A : Form} {c v : Space} {b x : Site}

theorem make_room (hα : 0 < α) (hB : 2 ≤ B) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ K ≥ (2:ℝ), ∀ s k : ℕ, 8*n ≤ s →
      4*n*(K+1)*(2:ℝ)^k ≤ s → Room α K s k B n (s/n) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (64*(B:ℝ)/α)
  let n := max (64*B) m
  have hn : 1 ≤ n := le_trans (by omega : 1 ≤ 64*B) (le_max_left ..)
  have he : 64*(B:ℝ) ≤ α*n := by
    rw [mul_comm α]
    exact (div_le_iff₀ hα).mp (hm.le.trans (Nat.cast_le.mpr (le_max_right ..)))
  refine ⟨n,hn,fun K hK s k hs hk => ?_⟩
  have hx : 8 ≤ s/n := (Nat.le_div_iff_mul_le hn).mpr hs
  have h₀ : s ≤ 2*n*(s/n) := by
    rw [mul_assoc]
    have hm' := Nat.mod_lt s hn
    have h₁ := Nat.mod_add_div s n
    have h₂ := Nat.le_mul_of_pos_right n (by omega : 0 < s/n)
    omega
  have h₁ : (s:ℝ) ≤ 2*n*(↑(s/n:ℕ):ℝ) := by exact_mod_cast h₀
  refine ⟨hn,hx,hB,hK,h₁,(Nat.mul_le_mul_right _ (le_max_left ..)).trans
    (Nat.mul_div_le _ _),?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
    rw [mul_assoc,← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_div_le _ _)) hα.le
  apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℝ) by have : 0 < n := hn; positivity)
  linarith only [hk,h₁]

theorem Room.thin_le (h : Room α K s k B n r) : 64*(r:ℝ) ≤ s := by
  exact_mod_cast (Nat.mul_le_mul_right r (show 64 ≤ 64*B by have := h.width; omega)).trans h.thin

theorem Room.flat_le (h : Room α K s k B n r) : 64*(r:ℝ) ≤ α*s := by
  have hB : (2:ℝ) ≤ B := by exact_mod_cast h.width
  exact (mul_le_mul_of_nonneg_right (show (64:ℝ) ≤ 64*B by linarith) (by positivity)).trans h.flat

theorem Room.child_scale (h : Room α K s k B n r) : (2:ℝ)^k ≤ r := by
  refine le_trans ?_ h.small
  exact le_mul_of_one_le_left (by positivity) (by linarith only [h.amp])

theorem Room.inside (h : Room α K s k B n r) (hA : ‖A‖ ≤ 1) (he : A v = 0)
    (hv : ‖v‖ = 1) (hj : j ≤ n) (hx : x ∈ region (node c v s n j) (B*r)) :
    strip c A α s x := by
  have h₀ := near_axis h.size ((by decide : 1 ≤ 2).trans h.width) hx
  have h₁ : 64*(B:ℝ)*r ≤ s := by exact_mod_cast h.thin
  exact strip_of_close hA he hv (Nat.cast_nonneg _) h.count hj
    (by linarith only [h₀,h₁,Nat.cast_nonneg (α := ℝ) s])
    (by linarith only [h₀,h.flat,norm_nonneg (point x - axis c v s n j)])

theorem Room.near_child (h : Room α K s k B n r)
    (hb : b ∈ region (node c v s n j) r) : ‖center k b - axis c v s n j‖ ≤ 4*r := by
  have hb' : b ∈ region (node c v s n j) (1*r) := by simpa using hb
  have h₁ := near_axis h.size le_rfl hb'
  push_cast at h₁
  have hc := center_near k b
  rw [norm_sub_rev] at hc
  exact (norm_sub_le_norm_sub_add_norm_sub _ (point b) _).trans
    ((add_le_add hc h₁).trans (by linarith only [h.child_scale]))

variable {I : Type} (loc : I → Site)

def child (K : ℝ) (k : ℕ) (b i : I) := enlarged K k (loc b) (loc i)

def good (C : Finset I) (A : Form) (α : ℝ) (s k : ℕ) (b i : I) : Prop :=
  i ∈ C ∧ (s:ℝ)/16 ≤ ‖point (loc i) - center k (loc b)‖ ∧
    -α*s ≤ A (point (loc i) - center k (loc b))

def tube (c : Space) (A : Form) (α : ℝ) (s : ℕ) (i : I) := strip c A α s (loc i)

variable {C : Finset I} {u y : I}

theorem Room.gate (h : Room α K s k B n r) (hA : ‖A‖ ≤ 1) (he : A v = 0)
    (hv : ‖v‖ = 1) (hj : j ≤ n)
    (hC : ∀ i, tube loc c A α s i → i ∈ C) (hu : tube loc c A α s u)
    (hb : loc y ∈ region (node c v s n j) r)
    (hd : (s:ℝ)/8 ≤ ‖point (loc u) - axis c v s n j‖) :
    Gate (child loc K k) (good loc C A α s k) (tube loc c A α s) u y := by
  have h₀ := h.near_child hb
  have h₁ : (s:ℝ)/16 ≤ ‖point (loc u) - center k (loc y)‖ := by
    linarith only [h₀,h.thin_le,
      hd.trans (norm_sub_le_norm_sub_add_norm_sub _ (center k (loc y)) _)]
  have h₂ (i : I) (hx : child loc K k y i) : ‖point (loc i) - center k (loc y)‖ ≤ r := by
    refine (Inside.norm_sub hx).trans (le_trans ?_ h.small)
    linarith only [show 0 < (2:ℝ)^k by positivity]
  refine ⟨?_,?_,hC u hu,h₁,?_⟩
  · intro i hx
    have h₃ := (norm_sub_le_norm_sub_add_norm_sub (point (loc i)) (center k (loc y))
      (axis c v s n j)).trans (add_le_add (h₂ i hx) h₀)
    exact strip_of_close hA he hv (Nat.cast_nonneg _) h.count hj
      (by linarith only [h.thin_le,h₃,Nat.cast_nonneg (α := ℝ) r])
      (by linarith only [h.flat_le,h₃,Nat.cast_nonneg (α := ℝ) r])
  · intro hx
    have h₃ : (8:ℝ) ≤ r := by exact_mod_cast h.size
    linarith only [h₃,h₁,h.thin_le,h₂ u hx]
  have h₃ := (A.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hA).trans h₀)
  rw [Real.norm_eq_abs,map_sub] at h₃
  have h₄ := transverse he c s n j
  rw [map_sub] at h₄
  have h₅ := (abs_le.mp hu.2).1
  rw [map_sub] at h₅ ⊢
  linarith only [h₅,h₄,(abs_le.mp h₃).2,h.flat_le,Nat.cast_nonneg (α := ℝ) r]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
end
