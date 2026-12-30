module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Base

/-! Mixed differences of the inserted limit along a ray. They are bounded by
the product of the steps, with a constant which depends on the order only.
The separation of the points and the length of the ray cancel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (position)
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S} {u : ℕ → ℕ} {t : ℝ}
    {P Q : FieldLaw 2} {n : ℕ} {E : Heat.SingleBond}

/-- The constant depends on the order and the number of spins only. -/
theorem mixed_bound (B : Base ν S hS p) (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (ht : 0 < t)
    (he : Heat.Insertion h E) (n k : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ (s : Fin n → Bool) (y : Config 2 n)
      (z V : Point 2) (σ : ℝ), 40 ≤ σ → (∀ i, σ ≤ dist z (y i)) →
      (∀ i j, i ≠ j → σ ≤ dist (y i) (y j)) → ‖V‖ ≤ σ/8 → ∀ l : List ℝ, l.length = k →
      (∀ η ∈ l, 0 < η) → l.sum ≤ 1 → ∀ x : ℝ, |x| ≤ 2 →
        |mixed l (fun x => E n s y (z + x • V) 0) x| ≤ M * l.prod := by
  obtain ⟨k₀,C,hC,hf⟩ := B.flow
  obtain ⟨M,hM,r₀,_,hbound⟩ := paired_bound B.free hS B.nonzero B.oneArm
    (decays B.free B.nonzero B.recovers hC hf ht.le) n k
  refine ⟨M * 15^k,by positivity,?_⟩
  intro s y z V σ hσ hz hy hV l hlk hl hsum x hx
  have hσ₀ : 0 < σ := by linarith only [hσ]
  have hyi : Function.Injective y := fun i j hij => by
    by_contra hne
    have := hy i j hne
    rw [hij,dist_self] at this
    linarith only [this,hσ₀]
  have hls : 0 ≤ l.sum := List.sum_nonneg fun η h => (hl η h).le
  have hfar (x' : ℝ) (hx' : |x'| ≤ 3) (i) : σ - |x'| * (σ/8) ≤ dist (z + x' • V) (y i) := by
    have h₁ := dist_triangle_left z (y i) (z + x' • V)
    have h₂ : dist (z + x' • V) z ≤ |x'| * (σ/8) := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hV (abs_nonneg _)
    linarith only [h₁,h₂,hz i]
  have hne (x' : ℝ) (h₁ : x ≤ x') (h₂ : x' ≤ x + l.sum) (i) : z + x' • V ≠ y i := by
    have hx₃ : |x'| ≤ 3 := by
      rw [abs_le] at hx ⊢
      constructor <;> linarith only [hx.1,hx.2,h₁,h₂,hsum]
    have h := hfar x' hx₃ i
    intro heq
    rw [heq,dist_self] at h
    nlinarith only [h,hx₃,hσ₀]
  let a (i : ℕ) := reciprocal (u i) (h.pos i)
  let w (i : ℕ) (η : ℝ) := cell (a i) (η • V)
  let b (i : ℕ) := cell (a i) (z + x • V)
  have hzz := Ratio.tendsto_atBot_of_vanishing (vanishing_reciprocal h.strict h.pos)
  have hlim := chain_limit B.free B.nonzero B.recovers h ht he s hyi z V 0 l x hne hl b
    ((tendsto_rounded (z + x • V)).comp hzz)
  have hU : Tendsto (fun i => (u i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.strict.tendsto_atTop
  have hprod : Tendsto (fun i => M * (l.map fun η => 15*η + 120/(σ * u i)).prod) atTop
      (𝓝 (M * (l.map fun η => 15*η).prod)) := by
    refine Tendsto.const_mul M ?_
    have h₀ : Tendsto (fun i => 120/(σ * (u i:ℝ))) atTop (𝓝 0) :=
      (hU.const_mul_atTop hσ₀).const_div_atTop 120
    clear hlim hsum hls hlk hne hl
    induction l with
    | nil => simp
    | cons η l ih =>
      simp only [List.map_cons,List.prod_cons]
      have h₁ : Tendsto (fun i => 15*η + 120/(σ * (u i:ℝ))) atTop (𝓝 (15*η)) := by
        simpa using h₀.const_add (15*η)
      exact h₁.mul ih
  have hfin : M * (l.map fun η => 15*η).prod = M * 15^k * l.prod := by
    rw [← hlk]
    clear hprod hlim hsum hls hlk hne hl
    induction l with
    | nil => simp
    | cons η l ih =>
      rw [List.map_cons,List.prod_cons,List.prod_cons,List.length_cons,pow_succ]
      linear_combination (15*η) * ih
  rw [← hfin]
  refine le_of_tendsto_of_tendsto hlim.abs hprod ?_
  have hrow := h.strict.tendsto_atTop.eventually (eventual_row B.free B.nonzero B.recovers t)
  filter_upwards [h.strict.tendsto_atTop.eventually hbound,hrow,
    hU.eventually_ge_atTop (max (r₀+1) (40*(k+10)))] with i hi hr hui
  have hR : (0:ℝ) < u i := Nat.cast_pos.mpr (h.pos i)
  have hu₁ : (r₀:ℝ) + 1 ≤ u i := (le_max_left _ _).trans hui
  have hu₂ : 40*((k:ℝ)+10) ≤ u i := (le_max_right _ _).trans hui
  let r := ⌊σ * (u i:ℝ) / 20⌋₊
  have hσR : 40 * (u i:ℝ) ≤ σ * u i := mul_le_mul_of_nonneg_right hσ hR.le
  have hr₁ : (r:ℝ) ≤ σ * u i / 20 := Nat.floor_le (by positivity)
  have hr₂ : σ * u i / 20 < r + 1 := Nat.lt_floor_add_one _
  have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hr₃ : σ * u i / 40 ≤ r := by linarith only [hr₂,hσR,hu₂,hk₀]
  have hrR : u i ≤ r := by exact_mod_cast (by linarith only [hr₃,hσR] : (u i:ℝ) ≤ r)
  have hr₀ : r₀ ≤ r := by
    exact_mod_cast (by linarith only [hu₁,hr₃,hσR] : (r₀:ℝ) ≤ r)
  have hrp : (0:ℝ) < r := by linarith only [hr₃,hσR,hR]
  have ha : (a i).val = (u i:ℝ)⁻¹ := rfl
  have hai : (u i:ℝ) * (a i).val = 1 := by rw [ha]; exact mul_inv_cancel₀ hR.ne'
  have hcn (y' : Point 2) : ‖cell (a i) y'‖ ≤ u i * ‖y'‖ + 1 := by
    have h₁ := mul_le_mul_of_nonneg_left (cell_norm (a i) y') hR.le
    rw [← mul_assoc,hai,one_mul,mul_add,hai] at h₁
    exact h₁
  have hcd (y₁ y₂ : Point 2) : u i * dist y₁ y₂ - 2 ≤ dist (cell (a i) y₁) (cell (a i) y₂) := by
    have h₁ := mul_le_mul_of_nonneg_left (cell_dist (a i) y₁ y₂) hR.le
    have h₂ : (u i:ℝ) * ((a i).val * dist (cell (a i) y₁) (cell (a i) y₂) + 2 * (a i).val) =
        dist (cell (a i) y₁) (cell (a i) y₂) + 2 := by
      linear_combination (dist (cell (a i) y₁) (cell (a i) y₂) + 2) * hai
    rw [h₂] at h₁
    linarith only [h₁]
  have hwn (η : ℝ) (hη : 0 < η) : ‖w i η‖ ≤ u i * (η * (σ/8)) + 1 := by
    refine (hcn (η • V)).trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ hR.le) 1)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hη]
    exact mul_le_mul_of_nonneg_left hV hη.le
  have hwsum : ((l.map (w i)).map (‖·‖)).sum ≤ u i * (l.sum * (σ/8)) + l.length := by
    clear hprod hlim hsum hls hlk hne hfin
    induction l with
    | nil => simp
    | cons η l ih =>
      have h₁ := hwn η (hl η List.mem_cons_self)
      have h₂ := ih fun η h => hl η (List.mem_cons_of_mem _ h)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at h₂ ⊢
      linarith only [h₁,h₂]
  have hwprod : (((l.map (w i)).map path).prod : ℕ) * ((r:ℝ)^l.length)⁻¹ ≤
      (l.map fun η => 15*η + 120/(σ * u i)).prod := by
    clear hprod hlim hsum hls hlk hne hfin hwsum
    induction l with
    | nil => simp
    | cons η l ih =>
      have hη := hl η List.mem_cons_self
      have h₂ := ih fun η h => hl η (List.mem_cons_of_mem _ h)
      have h₁ : (path (w i η):ℝ) * (r:ℝ)⁻¹ ≤ 15*η + 120/(σ * u i) := by
        rw [mul_inv_le_iff₀ hrp]
        refine ((path_norm _).trans (mul_le_mul_of_nonneg_left (hwn η hη) (by norm_num))).trans ?_
        have h₃ : 0 ≤ 15*η + 120/(σ * u i) := by positivity
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hr₃ h₃)
        field_simp
        ring
      simp only [List.map_cons,List.prod_cons,Nat.cast_mul,List.length_cons,pow_succ',mul_inv]
      have h₄ : (0:ℝ) ≤ (((l.map (w i)).map path).prod : ℕ) * ((r:ℝ)^l.length)⁻¹ := by positivity
      calc
        _ = ((path (w i η):ℝ) * (r:ℝ)⁻¹) *
            ((((l.map (w i)).map path).prod : ℕ) * ((r:ℝ)^l.length)⁻¹) := by ring
        _ ≤ _ := mul_le_mul h₁ h₂ h₄ (by positivity)
  have hμ := hr t ⟨ht.le,le_rfl⟩
  have hJ := paired_reading (ν := ν) (S := S) (p := p) (Reheat.row (Unit.T ν) t (u i)) (u i)
    (h.pos i) s (fun j => cell (a i) (y j))
  have hmain := chain_bound hJ (M := M / (r:ℝ)^k) (centered_continuous (Reheat.row (Unit.T ν) t (u i)) 0)
    (l.map (w i)) (b i) 0 fun α hα c hc => by
      rw [List.length_map,hlk] at hα
      have hα' : order α = k := by simpa [order] using hα
      rw [le_div_iff₀' (by positivity)]
      refine hi (h.pos i) t ⟨ht.le,le_rfl⟩ _ hμ s _ (b i + c) r hr₀ hrR ?_ ?_ α hα' 0
      · intro j
        have h₁ := hcd (z + x • V) (y j)
        have h₂ := hfar x (hx.trans (by norm_num)) j
        have h₃ := hc.trans hwsum
        rw [hlk] at h₃
        have h₄ : dist (b i) (cell (a i) (y j)) ≤ dist (b i + c) (cell (a i) (y j)) + ‖c‖ := by
          have h₇ := dist_triangle (b i) (b i + c) (cell (a i) (y j))
          have h₈ : dist (b i) (b i + c) = ‖c‖ := by
            rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
          linarith only [h₇,h₈]
        have h₅ : u i * (σ - 2*(σ/8)) ≤ u i * dist (z + x • V) (y j) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ h₂) hR.le
          nlinarith only [hx,hσ₀]
        have h₆ : u i * (l.sum * (σ/8)) ≤ u i * (1 * (σ/8)) := by gcongr
        change u i * dist (z + x • V) (y j) - 2 ≤ dist (b i) (cell (a i) (y j)) at h₁
        nlinarith only [h₁,h₃,h₄,h₅,h₆,hr₁,hσR,hu₂,hk₀]
      intro j j' hjj
      have h₁ := hcd (y j) (y j')
      have h₂ := mul_le_mul_of_nonneg_left (hy j j' hjj) hR.le
      nlinarith only [h₁,h₂,hr₁,hσR,hu₂,hk₀]
  rw [several_zero] at hmain
  refine hmain.trans ?_
  rw [← hlk,mul_div_assoc',div_eq_mul_inv,mul_right_comm,mul_comm M]
  exact mul_le_mul_of_nonneg_right hwprod hM.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference
