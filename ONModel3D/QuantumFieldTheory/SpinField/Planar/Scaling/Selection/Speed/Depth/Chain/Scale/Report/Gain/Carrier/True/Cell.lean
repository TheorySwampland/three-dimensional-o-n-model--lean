module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The corner combination of the letter cells against the averaged
reading of the spins alone. They agree up to translation differences by
one cell, a bounded contribution of the letters and moments of order
one. The same coordinates give the uniform moments for opposite layers. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Letter (Sensor)
open Stress.Fixed.Construction.Mesh.Root
open Block (region)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- The true spins in a box of cells. -/
theorem region_cells (c : Site) (L : ℕ) (a b : Site) : region c L (cells a b) =
    cuboid (fun j => c j + (2*L+1)*a j - L - 1) fun j => c j + (2*L+1)*b j + L + 1 := by
  have hw : (0:ℤ) < 2*L+1 := by positivity
  ext x
  rw [Block.mem_region,mem_cells,cuboid,Fintype.mem_piFinset]
  refine forall_congr' fun j => ?_
  rw [mem_Ioo]
  have hi : Block.index c L x j = (x j - c j + L)/(2*L+1) := by simp [Block.index,Block.width]
  rw [hi,Int.le_ediv_iff_mul_le hw,← Int.lt_add_one_iff (b := b j),Int.ediv_lt_iff_lt_mul hw]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor <;> linarith only [h₁,h₂]
  · rintro ⟨h₁,h₂⟩
    constructor <;> linarith only [h₁,h₂]

theorem spread (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) (hk : 1 ≤ k) : ∃ C, Spread ν k C := by
  obtain ⟨C,_,hx⟩ := tame_across hν 4
  refine ⟨C k^k,fun L c a b j hj hab => ?_⟩
  let a' : Site := fun i => c i + (2*L+1)*a i - L - 1
  let b' : Site := fun i => c i + (2*L+1)*b i + L + 1
  let g := (2*L+1)*((b j - a j).toNat - 1) + 1
  have hw : (0:ℤ) < 2*L+1 := by positivity
  have hg : ((g:ℕ):ℤ) = (2*L+1)*(b j - a j - 1) + 1 := by
    unfold g
    push_cast
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
  have hg₂ : 2 ≤ g := by
    have : (2*(L:ℤ)+1)*1 ≤ (2*L+1)*(b j - a j - 1) := mul_le_mul_of_nonneg_left (by omega) hw.le
    omega
  have hnear : region c L (slab a b j (a j)) = (cuboid a' b').filter
      fun x => x j ≤ c j + (2*L+1)*a j + L := by
    rw [← region_cells]
    ext x
    rw [Block.mem_region,slab,mem_filter,mem_filter,Block.mem_region]
    refine and_congr_right fun hx => ?_
    have hi : Block.index c L x j = (x j - c j + L)/(2*L+1) := by simp [Block.index,Block.width]
    have hx' := (mem_cells.mp hx j).1
    rw [← hx'.ge_iff_eq',hi,← Int.lt_add_one_iff,Int.ediv_lt_iff_lt_mul hw]
    constructor <;> intro h <;> linarith only [h]
  have hfar : region c L (slab a b j (b j)) = (cuboid a' b').filter
      fun x => c j + (2*L+1)*b j - L ≤ x j := by
    rw [← region_cells]
    ext x
    rw [Block.mem_region,slab,mem_filter,mem_filter,Block.mem_region]
    refine and_congr_right fun hx => ?_
    have hi : Block.index c L x j = (x j - c j + L)/(2*L+1) := by simp [Block.index,Block.width]
    have hx' := (mem_cells.mp hx j).2
    rw [← hx'.ge_iff_eq,hi,Int.le_ediv_iff_mul_le hw]
    constructor <;> intro h <;> linarith only [h]
  have ht := hx a' b' j (c j + (2*L+1)*a j + L) (c j + (2*L+1)*b j - L) g (4*g) hg₂
    (by rw [hg]; linarith only []) (by simp only [b']; omega) le_rfl fun i => by
      have h₁ : (2*(L:ℤ)+1)*(b i - a i) ≤ (2*L+1)*(b j - a j) :=
        mul_le_mul_of_nonneg_left (hab i) hw.le
      have h₂ : (2*(L:ℤ)+1)*2 ≤ (2*L+1)*(b j - a j) := mul_le_mul_of_nonneg_left hj hw.le
      push_cast
      rw [hg]
      simp only [a',b']
      linarith only [h₁,h₂,(Int.natCast_nonneg L)]
  rw [region_cells,hnear,hfar]
  exact ht.moment hk

/-- The corner combination of the eight boxes of two cells. -/
@[expose] def cell (L : ℕ) (σ : Ω) : ℝ :=
  ∑ h : Fin 3 → Bool, sign h * logZ (region 0 L (cells (step h) fun _ => 1)) σ

theorem cut_cell {A : Type} [Fintype A] {L : ℕ} {P : Sensor A 0 L} {κ : ℝ} (hκ : 0 < κ)
    (hP : Floor P κ) (hκ' : κ ≤ 1) (x : Site → A) (σ : Ω) :
    |cut P x 0 (fun _ => 1) σ - cell L σ| ≤ 64*|Real.log κ| := by
  have he : cut P x 0 (fun _ => 1) σ - cell L σ = ∑ h : Fin 3 → Bool, sign h *
      (load P x (cells (step h) fun _ => 1) σ - logZ (region 0 L (cells (step h) fun _ => 1)) σ) := by
    simp only [cut,corners,cell,zero_add,mul_sub,sum_sub_distrib]
  rw [he]
  have hb (h : Fin 3 → Bool) : |sign h * (load P x (cells (step h) fun _ => 1) σ -
      logZ (region 0 L (cells (step h) fun _ => 1)) σ)| ≤ 8*|Real.log κ| := by
    rw [abs_mul,abs_sign,one_mul]
    have hl := load_bounds hκ hP hκ' x (cells (step h) fun _ => 1) σ
    have hc : (cells (step h) fun _ => 1).card ≤ 8 := by
      rw [cells,Fintype.card_piFinset]
      refine (prod_le_prod (g := fun _ => 2) fun i _ => ?_).trans (by simp)
      rw [Int.card_Icc]
      simp only [step]
      split_ifs <;> omega
    have hn := Real.log_nonpos hκ.le hκ'
    rw [abs_of_nonpos hl.2,abs_of_nonpos hn]
    have hc' : ((cells (step h) fun _ => 1).card : ℝ) ≤ 8 := by exact_mod_cast hc
    have := mul_le_mul_of_nonpos_right hc' hn
    linarith only [hl.1,this]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun h _ => hb h).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  push_cast
  ring

theorem slack_cell (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ L : ℕ, 1 ≤ L → Slack ν (2*L+1) (9*(2*L+1)) C fun σ => cell L σ - reading L σ := by
  obtain ⟨C₁,hC₁,h₁⟩ := tame_beyond hν 3
  obtain ⟨C₂,hC₂,h₂⟩ := slack_turn hν 2
  obtain ⟨C₃,hC₃,h₃⟩ := slack_move hν 2
  refine ⟨fun k => C₁ k + C₂ k + C₃ k,fun k => by
    have := hC₁ k; have := hC₂ k; have := hC₃ k; positivity,fun L hL => ?_⟩
  let s := 2*L+1
  let l : Site := fun _ => -(L:ℤ)-1
  let e₀ : Fin 3 → Bool := fun _ => true
  have hl (i : Fin 3) : |l i| ≤ ((2:ℕ):ℤ)*s := by
    simp only [l,abs_le,s]
    push_cast
    omega
  have h₀ (σ : Ω) : cell L σ = wedge e₀ l (fun j => l j + s) (fun _ => 3*L+2) σ := by
    refine sum_congr rfl fun h _ => congrArg (sign h * ·) ?_
    rw [region_cells]
    refine congrArg (logZ · σ) (congrArg₂ cuboid (funext fun j => ?_) (funext fun j => ?_))
    · simp only [Pi.zero_apply,step,ends,e₀,l,s,ite_true]
      split_ifs <;> push_cast <;> ring
    · simp only [Pi.zero_apply,e₀,ite_true]
      ring
  have a₁ := h₁ e₀ l (fun j => l j + s) (fun _ => 3*L+2) (reach s e₀ l) s (3*s) (by omega) le_rfl
    (fun j => by simp only [e₀,ite_true,l,s]; push_cast; omega)
    fun j => by simp only [e₀,ite_true,l,s,reach]; push_cast; omega
  have hone (i : Choice L) : Slack ν s (9*s) (fun k => C₁ k + C₂ k + C₃ k) fun σ =>
      cell L σ - corner s i.1 (base i) σ := by
    have a₂ := h₂ i.1 s l (by omega) hl
    have a₃ := h₃ i.1 s l (base i) (by omega) hl fun j => by
      have := base_bound i j
      simp only [s]
      push_cast
      omega
    convert ((Slack.of_tame a₁).add a₂).add a₃ using 2 with σ
    rw [h₀,← corner_wedge]
    ring
  have hs := Slack.sum univ (fun k => by have := hC₁ k; have := hC₂ k; have := hC₃ k; positivity)
    (blend_weight L).le fun i _ => hone i
  convert hs using 2 with k σ
  · exact (one_mul _).symm
  · rw [reading_blend,blend]
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    have hw := blend_weight L
    have hp : |(64 * ((box L).card:ℝ)^3)⁻¹| = (64 * ((box L).card:ℝ)^3)⁻¹ :=
      abs_of_nonneg (by positivity)
    simp only [hp] at hw
    rw [hw,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
