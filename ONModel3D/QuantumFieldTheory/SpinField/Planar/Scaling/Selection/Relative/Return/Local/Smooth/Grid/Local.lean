module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Refinement
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! On a smaller closed ball, a rounded normalized difference
changes between successive grids by a summable mesh error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid

open Filter Finset Metric
open scoped Topology

variable {I E : Type} [DecidableEq I] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def sample (b : ℕ) (F : ℕ → (I → ℤ) → E) (w : List I) (k : ℕ) (y : I → ℝ) : E :=
  normalized b k (F k) w (snap b k y)

omit [DecidableEq I] [Fintype I] in
theorem mesh_succ_le {b : ℕ} (hb : 1 ≤ b) (k : ℕ) : mesh b (k+1) ≤ mesh b k := by
  have hb' : (1:ℝ) ≤ b := Nat.one_le_cast.mpr hb
  simp only [mesh,pow_succ,mul_inv]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hb') _))
    (inv_le_one_of_one_le₀ hb')

private theorem bounded_difference_on_ball {b k : ℕ} (hb : 0 < b)
    (F : (I → ℤ) → E) (w : List I) {c : I → ℝ} {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (h : ∀ i z, point b k z ∈ closedBall c R → ‖normalized b k F (i :: w) z‖ ≤ D)
    {x y : I → ℤ} (hx : point b k x ∈ closedBall c R) (hy : point b k y ∈ closedBall c R) :
    ‖normalized b k F w y-normalized b k F w x‖ ≤
      (mesh b k*D)*(Fintype.card I:ℝ)*‖y-x‖ := by
  refine norm_sub_le_of_axis_norm _ _ _ (mul_nonneg (mesh_pos hb k).le hD) ?_
  intro i z hz _
  rw [normalized_forward hb,norm_smul,Real.norm_of_nonneg (mesh_pos hb k).le]
  exact mul_le_mul_of_nonneg_left (h i z (point_mem_closedBall hz hR hx hy)) (mesh_pos hb k).le

theorem sample_step {b : ℕ} (hb : 1 < b) {U : Set (I → ℝ)} {F : ℕ → (I → ℤ) → E}
    (hF : Estimates b U F) (w : List I) {c : I → ℝ} {R : ℝ} (hR : 0 < R)
    (hK : closedBall c (2*R) ⊆ U) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop, ∀ y ∈ closedBall c R,
      ‖sample b F w (k+1) y-sample b F w k y‖ ≤ C*(k+2:ℝ)^N*mesh b k := by
  let K := closedBall c (2*R)
  let B := (b:ℝ)*(w.length+1)
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hb₁ : (1:ℝ) ≤ b := Nat.one_le_cast.mpr hb.le
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hBw : (w.length:ℝ) ≤ B := by
    dsimp only [B]
    calc
      _ ≤ (w.length:ℝ)+1 := le_add_of_nonneg_right zero_le_one
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hb₁
  have hBb : (b:ℝ) ≤ B := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hBbw : (b:ℝ)*w.length ≤ B :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)
  obtain ⟨hD,hF⟩ := hF K (isCompact_closedBall c (2*R)) hK
  obtain ⟨A,hA,hF⟩ := hF (w.length+1)
  choose N C hC hD using fun i : I => hD (i :: w)
  let N₀ := univ.sup N
  let C₀ := ∑ i, C i
  have hC₀ : 0 ≤ C₀ := sum_nonneg fun i _ => hC i
  have hfine : ∀ᶠ k : ℕ in atTop, ∀ i z, point b (k+1) z ∈ K →
      ‖normalized b (k+1) (F (k+1)) (i :: w) z‖ ≤ C₀*(k+2:ℝ)^N₀ := by
    have he := (eventually_all_finset (univ : Finset I)).mpr (fun i _ => hD i)
    have hz := (tendsto_add_atTop_nat 1).eventually he
    filter_upwards [hz] with k hk i z hzk
    have hN : N i ≤ N₀ := le_sup (f := N) (mem_univ i)
    have hCi : C i ≤ C₀ := single_le_sum (fun j _ => hC j) (mem_univ i)
    refine (normalized_bound hb₀ _ _ _ _ (hk i (mem_univ i) z hzk)).trans ?_
    rw [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
    have hb₂ : (1:ℝ) ≤ (k+2:ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) k]
    exact mul_le_mul hCi (pow_le_pow_right₀ hb₂ hN)
      (by positivity) hC₀
  let D := 2*C₀*(Fintype.card I:ℝ)*B + (2:ℝ)^w.length*A
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hmesh : ∀ᶠ k in atTop, (B+1)*mesh b k ≤ R := by
    have ht : Tendsto (fun k => (B+1)*mesh b k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_mesh hb).const_mul (B+1)
    exact (ht.eventually_lt_const hR).mono fun _ h => h.le
  refine ⟨N₀,D,hD₀,?_⟩
  filter_upwards [hF,hfine,hmesh] with k hk hf hm y hy
  let z := snap b k y
  let z₁ := snap b (k+1) y
  let u := b • z
  let P := C₀*(k+2:ℝ)^N₀
  let L := mesh b (k+1)*P*(Fintype.card I:ℝ)*B
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hcover (j : ℕ) (p : I → ℤ) (hp : point b j p = point b k z) (hj : mesh b j ≤ mesh b k)
      (a : I → ℤ) (ha : ‖a-p‖ ≤ B) : point b j a ∈ K := by
    have hdist : dist (point b j a) (point b j p) ≤ mesh b k*B := by
      rw [point_dist hb₀]
      exact mul_le_mul hj ha (norm_nonneg _) (mesh_pos hb₀ k).le
    have hz : dist (point b j p) y ≤ mesh b k := by
      rw [hp]
      exact point_snap_dist hb₀ k y
    have hy' := mem_closedBall.mp hy
    apply mem_closedBall.mpr
    calc
      _ ≤ dist (point b j a) (point b j p)+(dist (point b j p) y+dist y c) :=
        (dist_triangle (point b j a) (point b j p) c).trans
          (add_le_add le_rfl (dist_triangle (point b j p) y c))
      _ ≤ mesh b k*B+(mesh b k+R) := add_le_add hdist (add_le_add hz hy')
      _ ≤ 2*R := by nlinarith only [hm]
  have hcoarse (a : I → ℤ) (ha : ‖a-z‖ ≤ B) : point b k a ∈ K :=
    hcover k z rfl le_rfl a ha
  have hfine' (a : I → ℤ) (ha : ‖a-u‖ ≤ B) : point b (k+1) a ∈ K :=
    hcover (k+1) u (point_dilate hb₀ k z) (mesh_succ_le hb.le k) a ha
  have h0 : point b (k+1) u ∈ K := hfine' u (by simpa using hB)
  have hcompare (a : I → ℤ) (ha : ‖a-u‖ ≤ B) :
      ‖normalized b (k+1) (F (k+1)) w a-normalized b (k+1) (F (k+1)) w u‖ ≤ L :=
    (bounded_difference_on_ball hb₀ (F (k+1)) w (by positivity) hP hf h0 (hfine' a ha)).trans
      (mul_le_mul_of_nonneg_left ha
        (mul_nonneg (mul_nonneg (mesh_pos hb₀ (k+1)).le hP) (Nat.cast_nonneg _)))
  have hshift := hcompare z₁ ((norm_snap_refine_le hb₀ k y).trans hBb)
  have hrefine := normalized_refine hb₀ k w (F k) (F (k+1)) z
    (fun a ha => hk a (hcoarse a (ha.trans hBw))) (fun a ha => by
      rw [norm_sub_rev]
      exact hcompare a (ha.trans hBbw))
  have hprice : ((b:ℝ)^k)^w.length*((2:ℝ)^w.length*(A*(mesh b k)^(w.length+1))) =
      (2:ℝ)^w.length*A*mesh b k := by
    let X := ((b:ℝ)^k)^w.length
    have hX : 0 < X := pow_pos (pow_pos (Nat.cast_pos.mpr hb₀) _) _
    rw [pow_succ (mesh b k)]
    have e : (mesh b k)^w.length = X⁻¹ := by rw [mesh,inv_pow]
    rw [e]
    change X*((2:ℝ)^w.length*(A*(X⁻¹*mesh b k))) = _
    calc
      _ = (X*X⁻¹)*((2:ℝ)^w.length*A*mesh b k) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hX.ne',one_mul]
  rw [hprice] at hrefine
  change ‖normalized b (k+1) (F (k+1)) w z₁-normalized b k (F k) w z‖ ≤ _
  refine (show ‖normalized b (k+1) (F (k+1)) w z₁-normalized b k (F k) w z‖ ≤
      ‖normalized b (k+1) (F (k+1)) w z₁-normalized b (k+1) (F (k+1)) w u‖+
      ‖normalized b (k+1) (F (k+1)) w u-normalized b k (F k) w z‖ by
        simpa only [dist_eq_norm] using dist_triangle (normalized b (k+1) (F (k+1)) w z₁)
          (normalized b (k+1) (F (k+1)) w u) (normalized b k (F k) w z)).trans
    ((add_le_add hshift hrefine).trans ?_)
  have hk₂ : (1:ℝ) ≤ (k+2:ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hpoly : 1 ≤ (k+2:ℝ)^N₀ := one_le_pow₀ hk₂
  have hL : L ≤ mesh b k*P*(Fintype.card I:ℝ)*B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mesh_succ_le hb.le k) hP) (Nat.cast_nonneg _)) hB
  have hA' : (2:ℝ)^w.length*A*mesh b k ≤
      (2:ℝ)^w.length*A*mesh b k*(k+2:ℝ)^N₀ :=
    le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by positivity) hA) (mesh_pos hb₀ k).le) hpoly
  refine (add_le_add hL (add_le_add hL hA')).trans_eq ?_
  dsimp only [D,P]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid
end
