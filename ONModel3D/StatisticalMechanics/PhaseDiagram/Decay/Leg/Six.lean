module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Remote
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Mark
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Regular
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Positive.Limit

/-! Three double labels on an inner shell and two far windows, the second line of
reconnect/backward.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open MeasureTheory
open Growth hiding Exchange
open Duration (Window windowed unit two)
open Tensor (point)
open Combine (IsShell)
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_sub)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

/-- The outer windows of the backward comparison are far windows. -/
theorem farWindow_of_shell (p : Profile i j ν) {a b C : ℝ} {s : ℕ} (hs : 0 < s) {w : Window}
    (hw : IsShell i j ν a b C s w) : FarWindow i j ν (a / 2) (max C 1) ⌈b⌉₊ s w := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  refine ⟨hw.nonneg,?_,fun x hx => mem_shell.mpr ?_,fun x => (hw.height x).trans ?_⟩
  · rintro rfl
    have h := hw.unit
    have h₀ : two i j ν (unit 0) 0 = 0 := by
      simp [two,windowed,Duration.spread,Duration.window]
    rw [h₀] at h
    exact zero_ne_one h
  · obtain ⟨h₁,h₂⟩ := hw.support x hx
    have h₃ := Tensor.radius_le_norm hs x
    have h₄ := Chain.norm_point_radius hs x
    constructor
    · have h₅ : (radius x : ℝ) ≤ ⌈b⌉₊ * s :=
        h₃.trans (mul_le_mul_of_nonneg_right (h₂.trans (Nat.le_ceil b)) hs'.le)
      exact_mod_cast h₅
    · have := mul_le_mul_of_nonneg_right h₁ hs'.le
      linarith
  · have := p.pos s
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)

theorem guard_window (x : Site) (w : Window) (y : Site) :
    doubledWindow ![x,0,y] (fun _ : Bool => w) {0,1} ∅ = Backward.guard (unit 0) (unit x) 0 2 ∧
      doubledWindow ![x,0,y] (fun _ : Bool => w) {2} Finset.univ =
        Backward.guarded (unit y) w 2 := by
  constructor
  · have h : ({0,1} : Finset (Fin 3)).val = {0,1} := rfl
    simp only [doubledWindow,Backward.guard,h,Finset.empty_val,Multiset.map_zero,add_zero]
    change ({unit x,unit 0} : Multiset Window) + {unit x,unit 0} = {unit x,unit x} + {unit 0,unit 0}
    simp only [Multiset.insert_eq_cons,← Multiset.singleton_add]
    abel
  · have h : (Finset.univ : Finset Bool).val.map (fun _ => w) = {w,w} := rfl
    simp only [doubledWindow,Backward.guarded,h,Finset.singleton_val,Multiset.map_singleton]
    rfl

/-- The six-label bound of reconnect/backward.md (5). -/
theorem six_within (h : BoundaryState β ν) (hij : i ≠ j) (hr : Chain.Regular i j ν) {a : ℝ}
    (ha : 0 < a) (b C : ℝ) : ∃ ρ : ℝ, 1 < ρ ∧ ρ < 3 / 2 ∧ ∃ K : ℝ, ∀ δ : ℝ,
      Backward.Within i j ν δ (Backward.IsSix i j ν a b C ρ K) := by
  have p := profile h hij
  let ρ : ℝ := 5/4
  have hρ : 0 ≤ ρ := by unfold ρ; norm_num
  obtain ⟨C₀,r₀,hrec⟩ := hr ρ (by unfold ρ; norm_num)
  let L := ⌈b⌉₊
  obtain ⟨A,k,s₀,hA,hk,hfar⟩ := far_table h hij hρ (by unfold ρ; norm_num) C₀ (half_pos ha)
    (lt_max_of_lt_right one_pos : 0 < max C 1) L L 5
  obtain ⟨m,hm⟩ := exists_nat_ge (max 1 (2 / a))
  have hm₁ : 1 ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hma : 1 ≤ a / 2 * m := by
    have := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hm)
    linarith
  let n₀ := max r₀ (max s₀ m)
  let K := A * (((2 * m : ℕ) : ℝ) ^ ρ) ^ 3 * (max C₀ 1) ^ 3 * (2 * √2)
  refine ⟨ρ,by unfold ρ; norm_num,by unfold ρ; norm_num,K,fun _ => ⟨1,one_pos,k,n₀,?_⟩⟩
  intro m' hm' n hn _ _ w hw x hx y hy
  let r := 2 ^ m'
  let s := 2 ^ n
  have hnr : n₀ ≤ r := hm'.trans Nat.lt_two_pow_self.le
  have hr₀ : r₀ ≤ r := (le_max_left _ _).trans hnr
  have hmr : m ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hnr
  have hrs : r ≤ s := Nat.pow_le_pow_right two_pos (by omega)
  have hs₀ : s₀ ≤ s := (((le_max_left _ _).trans (le_max_right _ _)).trans hnr).trans hrs
  have hkrs : k * r ≤ s := by
    calc k * r ≤ 2 ^ k * 2 ^ m' := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (m' + k) := by rw [← pow_add,add_comm]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  have hr₁ : 1 ≤ r := Nat.one_le_two_pow
  have hr' : (0:ℝ) < r := by exact_mod_cast hr₁
  have hg := p.pos r
  have hb := p.double_pos r
  have hBr := p.envelope_pos (ρ := ρ) hr₁
  -- the inner shell
  have inner {z : Site} (hz : z ∈ Backward.shell a b (2 ^ m')) :
      radius z ≤ L * r ∧ r / m ≤ radius z := by
    classical
    obtain ⟨-,h₁,h₂⟩ := Finset.mem_filter.mp hz
    have h₃ := Tensor.radius_le_norm (r := r) (by omega) z
    have h₄ := Chain.norm_point_radius (R := r) (by omega) z
    constructor
    · have h₅ : (radius z : ℝ) ≤ L * r :=
        h₃.trans (mul_le_mul_of_nonneg_right (h₂.trans (Nat.le_ceil b)) hr'.le)
      exact_mod_cast h₅
    · have h₅ : a / 2 * r ≤ radius z := by
        have := mul_le_mul_of_nonneg_right h₁ hr'.le
        linarith
      refine Nat.div_le_of_le_mul ?_
      have h₆ : (r:ℝ) ≤ m * radius z := by
        calc (r:ℝ) ≤ a / 2 * m * r := le_mul_of_one_le_left hr'.le hma
          _ = m * (a / 2 * r) := by ring
          _ ≤ _ := by gcongr
      exact_mod_cast h₆
  obtain ⟨hx₁,hx₂⟩ := inner hx
  obtain ⟨hy₁,hy₂⟩ := inner hy
  let q := r / m
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hqr : q ≤ r := Nat.div_le_self _ _
  have hrq : r ≤ 2 * m * q := by
    have h₁ := Nat.div_add_mod r m
    have h₂ := Nat.mod_lt r (by omega : 0 < m)
    have h₃ : m * 1 ≤ m * q := Nat.mul_le_mul_left m hq
    change m * q + r % m = r at h₁
    calc r ≤ m * q + m * q := by omega
      _ = _ := by ring
  let e := max 1 (min (radius (x - y)) q)
  have he₁ : 1 ≤ e := le_max_left _ _
  have heq : e ≤ q := max_le hq (min_le_right _ _)
  have hD := (guard_window x w y)
  have hT := hfar r s hr₁ hs₀ hkrs (hrec s (hr₀.trans hrs)) ![x,0,y] ![e,q,e]
    (fun _ : Bool => w) {0,1} {2} Finset.univ (fun _ => farWindow_of_shell p (by omega) hw) (by
      intro k
      fin_cases k
      exacts [hx₁,by simp,hy₁]) (by
      intro k
      fin_cases k
      exacts [⟨he₁,heq.trans hqr⟩,⟨hq,hqr⟩,⟨he₁,heq.trans hqr⟩]) (by
      have h₀ : e ≤ max 1 (radius (x - y)) := max_le_max le_rfl (min_le_left _ _)
      have h₁ : radius (x - 0) = radius x := by rw [sub_zero]
      have h₂ : radius (0 - x) = radius x := by rw [zero_sub,radius_neg]
      have h₃ : radius (y - 0) = radius y := by rw [sub_zero]
      have h₄ : radius (0 - y) = radius y := by rw [zero_sub,radius_neg]
      intro k l hkl
      fin_cases k <;> fin_cases l
      · exact (hkl rfl).elim
      · exact le_max_of_le_right (h₁.symm ▸ heq.trans hx₂)
      · exact h₀
      · exact le_max_of_le_right (h₂.symm ▸ hx₂)
      · exact (hkl rfl).elim
      · exact le_max_of_le_right (h₄.symm ▸ hy₂)
      · exact (radius_comm x y) ▸ h₀
      · exact le_max_of_le_right (h₃.symm ▸ heq.trans hy₂)
      · exact (hkl rfl).elim) (by decide) (by simp)
  rw [hD.1,hD.2] at hT
  refine hT.trans ?_
  have hprod : ∏ k ∈ ({0,1} ∪ {2} : Finset (Fin 3)), envelope i j ν ρ (![e,q,e] k) =
      envelope i j ν ρ e * envelope i j ν ρ q * envelope i j ν ρ e := by
    rw [show ({0,1} ∪ {2} : Finset (Fin 3)) = Finset.univ by decide,Fin.prod_univ_three]
    rfl
  rw [hprod,Finset.card_univ,Fintype.card_bool,inv_pow,Real.sq_sqrt hg.le]
  -- the smoothed amplitudes
  let D := Backward.ratio (2 ^ m') x y
  let den : ℝ := max 1 (min ‖x - y‖ ((2 ^ m' : ℕ) : ℝ))
  have hden : 0 < den := lt_max_of_lt_left one_pos
  have hDdef : D = r / den := rfl
  have hD₀ : 0 < D := by rw [hDdef]; positivity
  have hrec' : envelope i j ν ρ r ≤ max C₀ 1 * double i j ν r :=
    ((record_iff hr₁).mp (hrec r hr₀)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)
  have hEq : envelope i j ν ρ q ≤ ((2 * m : ℕ) : ℝ) ^ ρ * (max C₀ 1 * double i j ν r) :=
    (envelope_near p hρ hq hr₁ hrq (by omega)).trans
      (mul_le_mul_of_nonneg_left hrec' (by positivity))
  have hEe : envelope i j ν ρ e ≤ ((2 * m : ℕ) : ℝ) ^ ρ * D ^ ρ * (max C₀ 1 * double i j ν r) := by
    refine (envelope_scale he₁ (heq.trans hqr)).trans (mul_le_mul ?_ hrec' hBr.le (by positivity))
    rw [← Real.mul_rpow (by positivity) hD₀.le]
    refine Real.rpow_le_rpow (by positivity) ?_ hρ
    have he₀ : (0:ℝ) < e := by exact_mod_cast he₁
    have hde : den ≤ ((2 * m : ℕ) : ℝ) * e := by
      have hnorm : ‖x - y‖ = radius (x - y) := (radius_cast _).symm
      have h₁ : max 1 (min (radius (x - y)) r) ≤ 2 * m * e := by
        rcases le_total (radius (x - y)) q with h | h
        · have : e = max 1 (radius (x - y)) := by unfold e; rw [min_eq_left h]
          calc max 1 (min (radius (x - y)) r) ≤ e := by
                rw [this]; exact max_le_max le_rfl (min_le_left _ _)
            _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
        · have : e = q := by unfold e; rw [min_eq_right h]; exact max_eq_right hq
          rw [this]
          exact (max_le hr₁ (min_le_right _ _)).trans hrq
      unfold den
      rw [hnorm]
      exact_mod_cast h₁
    rw [hDdef,← mul_div_assoc,div_le_div_iff₀ he₀ hden]
    calc (r:ℝ) * den ≤ r * (((2 * m : ℕ) : ℝ) * e) := by gcongr
      _ = _ := by ring
  have hu : double i j ν r = √2 * axial i j ν r * Ratio.relative i j ν m' := by
    unfold Ratio.relative
    have : (√2:ℝ) ≠ 0 := by positivity
    change _ = √2 * axial i j ν r * (double i j ν r / (√2 * axial i j ν r))
    field_simp
  have h2 : √2 ^ 3 = 2 * √2 := by
    rw [pow_succ,Real.sq_sqrt (by norm_num)]
  have hDD : D ^ (2 * ρ) = D ^ ρ * D ^ ρ := by rw [two_mul,Real.rpow_add hD₀]
  have hEe₀ := (p.envelope_pos (ρ := ρ) he₁).le
  have hEq₀ := (p.envelope_pos (ρ := ρ) hq).le
  calc _ ≤ A * (((2 * m : ℕ) : ℝ) ^ ρ * D ^ ρ * (max C₀ 1 * double i j ν r) *
          (((2 * m : ℕ) : ℝ) ^ ρ * (max C₀ 1 * double i j ν r)) *
          (((2 * m : ℕ) : ℝ) ^ ρ * D ^ ρ * (max C₀ 1 * double i j ν r))) * (axial i j ν r)⁻¹ := by
        gcongr
    _ = A * (((2 * m : ℕ) : ℝ) ^ ρ) ^ 3 * (max C₀ 1) ^ 3 * (D ^ ρ * D ^ ρ) *
          (double i j ν r ^ 3 * (axial i j ν r)⁻¹) := by ring
    _ = A * (((2 * m : ℕ) : ℝ) ^ ρ) ^ 3 * (max C₀ 1) ^ 3 * (D ^ ρ * D ^ ρ) *
          (√2 ^ 3 * Ratio.relative i j ν m' ^ 3 * axial i j ν r ^ 2) := by
        rw [hu]; field_simp
    _ = K * Ratio.relative i j ν m' ^ 3 * axial i j ν (2 ^ m') ^ 2 * D ^ (2 * ρ) := by
        rw [h2,hDD]; unfold K; ring

/-- The bound in the form of reconnect/backward.md (5). -/
theorem six_label (h : BoundaryState β ν) (hij : i ≠ j) (hr : Chain.Regular i j ν) {a : ℝ}
    (ha : 0 < a) (b C : ℝ) : Backward.SixLabel i j ν a b C := by
  obtain ⟨ρ,h1,h2,K,hK⟩ := six_within h hij hr ha b C
  exact ⟨ρ,h1,h2,K,1,one_pos,hK 1⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end
