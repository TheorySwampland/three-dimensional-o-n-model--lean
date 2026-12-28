module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Definition

/-! The retained observations of a distant cell are purely exterior observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open Height.Distance

variable {I : Type} (N : Nets) (r : ℕ) (ω : Nets.Sample)
    (j : I → Nets.Label) (A B : Finset I)

/-- Radius of the unobserved cube after removing nearby readings. -/
def scale (d : ℝ) := ⌊d/2⌋₊

/-- A discarded signal is zero and carries only its original noise. -/
def retained (S : Finset Site) (d : ℝ) (w : Coordinate N r ω j A B → ℝ) (i : I) :=
  reveal (pointReading (position N r ω j A B) w) (select (cut N r ω j A B S d i)) 0

theorem retained_cont (S : Finset Site) (d : ℝ) (w : Coordinate N r ω j A B → ℝ) (i : I)
    (u) : Continuous (retained N r ω j A B S d w i u) := by
  rw [retained, reveal_zero]
  split
  · exact continuous_const
  exact continuous_pointReading _ _ _

variable {N r ω j A B} {x y c : Site} {S : Finset Site} {i : I} {d : ℝ}

theorem retained_zero (h : close N r ω j S d i) (w : Coordinate N r ω j A B → ℝ) :
    retained N r ω j A B S d w i = 0 := by
  funext u
  rw [retained, reveal_zero, select, cut_all A B h]
  rfl

theorem mean_retained_close (h : close N r ω j S d i) (w : Coordinate N r ω j A B → ℝ)
    (μ : Grid.Law) (X : Observable) (p : Sample (SpinConfiguration 2) (Coordinate N r ω j A B × Fin 2)) :
    Posterior.Precision.mean μ (retained N r ω j A B S d w i) X p = ∫ x, X x ∂μ.toMeasure := by
  rw [retained_zero h w]
  let T : Coordinate N r ω j A B × Fin 2 → Observable := 0
  let y := Posterior.Precision.report T p
  change (∫ x, X x ∂Posterior.Precision.post μ T y) = _
  rw [integral_post μ (S := T) (fun _ => measurable_const)]
  simp only [Posterior.posterior, Posterior.likelihood, T, Pi.zero_apply, sub_zero,
    integral_mul_const, integral_const, probReal_univ, one_smul]
  exact mul_div_cancel_right₀ _ (Real.exp_ne_zero _)

theorem scale_lower (hd : 4 ≤ d) : d / 4 ≤ (scale d : ℝ) := by
  unfold scale
  linarith only [hd, Nat.lt_floor_add_one (d/2)]

theorem scale_pos (hd : 4 ≤ d) : 1 ≤ scale d := by
  exact_mod_cast (show (1:ℝ) ≤ scale d by linarith only [hd,scale_lower hd])

theorem scale_upper (hd : 0 ≤ d) : (scale d : ℝ) ≤ d / 2 :=
  Nat.floor_le (by positivity)

theorem scale_mem (hd : 0 ≤ d) (hy : y ∈ move x (box (scale d - 1))) :
    ‖x - y‖ ≤ d := by
  rw [norm_sub_rev]
  exact ((Block.mem_move_box ..).mp hy).trans ((Nat.cast_le.mpr (Nat.sub_le _ 1)).trans
    ((scale_upper hd).trans (by linarith)))

theorem far_pins (hd : 0 ≤ d) (hx : x ∈ Cell.sites N r ω (j i))
    (hf : ¬ close N r ω j S d i) : Disjoint S (move x (box (scale d - 1))) := by
  refine Finset.disjoint_left.mpr fun y hy hu => hf ⟨x,hx,y,hy,?_⟩
  exact (scale_mem hd hu).trans (by linarith)

theorem far_diameter (hd : 4 ≤ d) (hf : Fine N d)
    (hx : x ∈ Cell.sites N r ω (j i)) (hy : y ∈ Cell.sites N r ω (j i)) :
    ‖x - y‖ ≤ (scale d : ℝ) / 32 := by
  exact (diameter hf hx hy).trans (by linarith only [scale_lower hd])

theorem diameter_ratio {u : ℝ} {W : ℕ} {q : Nets.Label} (hu : 0 < u)
    (hd : 4 ≤ u * (W:ℝ)) (hl : N.length q.1 ≤ W)
    (hx : x ∈ Cell.sites N r ω q) (hy : y ∈ Cell.sites N r ω q) :
    ‖x-y‖ / (scale (u*W) : ℝ) ≤ (8/u) * (1/(N.k:ℝ)) := by
  have hs : 0 < (scale (u*W) : ℝ) := Nat.cast_pos.mpr (scale_pos hd)
  have hk : 0 < (N.k:ℝ) := Nat.cast_pos.mpr N.k_pos
  have hxy : ‖x-y‖ ≤ 2 * (W:ℝ) / N.k := by
    rw [← Grid.norm_embed, Grid.embed_sub, mul_div_assoc, two_mul]
    have h := norm_sub_le_norm_sub_add_norm_sub (Grid.embed x) (N.point ω q) (Grid.embed y)
    rw [norm_sub_rev (N.point ω q) (Grid.embed y)] at h
    have hq := div_le_div_of_nonneg_right hl hk.le
    exact h.trans (add_le_add ((position_bound hx).trans hq) ((position_bound hy).trans hq))
  refine (div_le_iff₀ hs).mpr (hxy.trans ?_)
  have he : u * W / 4 ≤ (scale (u*W) : ℝ) := scale_lower hd
  have he' := he
  rw [mul_comm u (W:ℝ)] at he'
  field_simp
  linarith only [he,he']

theorem far_box {W : ℕ} (hd : 0 ≤ d) (hw : d ≤ W) (hx : x ∈ move c (box (7*W))) :
    move x (box (5 * scale d)) ⊆ move c (box (20 * W)) := by
  intro y hy
  have h₁ := (Block.mem_move_box ..).mp hx
  have h₂ := (Block.mem_move_box ..).mp hy
  rw [Block.mem_move_box]
  push_cast at h₁ h₂ ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub y x c).trans
    (by linarith only [Nat.cast_nonneg (α := ℝ) W,h₁,h₂,hw,scale_upper hd])

theorem retained_depends (hd : 0 ≤ d) (hx : x ∈ Cell.sites N r ω (j i))
    (w : Coordinate N r ω j A B → ℝ) (u : Coordinate N r ω j A B × Fin 2) :
    DependsOn (retained N r ω j A B S d w i u) (↑(move x (box (scale d - 1))) : Set Site)ᶜ := by
  rw [retained, reveal_zero]
  intro σ τ h
  split
  · rfl
  rename_i hn
  have he : position N r ω j A B u.1 ∉ move x (box (scale d - 1)) :=
    fun hu => hn ((cut_iff u.1).mpr (.inr ⟨x,hx,scale_mem hd hu⟩))
  rw [pointReading, pointReading, h _ he]

open NonGaussian (boxSum)

theorem retained_far {ν : Grid.Law} {C : ℝ} (h : Far.Estimate ν C) {W : ℕ}
    (hd : 4 ≤ d) (hw : d ≤ W) (hf : Fine N d) (hfar : ¬ close N r ω j S d i)
    (hx : x ∈ Cell.sites N r ω (j i)) (hy : y ∈ Cell.sites N r ω (j i))
    (hp : x ∈ move c (box (7*W))) (w : Coordinate N r ω j A B → ℝ) (a : Fin 2) :
    let μ := Far.law (move c (box (20*W)))
    let g := retained N r ω j A B S d w i
    let t := scale d
    Far.gain μ S g (Far.field x a) ≤ C * (boxSum ν t / (t:ℝ)^3) ∧
    Far.gain μ S g (Far.field x a - Far.field y a) ≤
      C * (boxSum ν t / (t:ℝ)^3) * (‖x-y‖ / t) := by
  have hd' : 0 ≤ d := by linarith
  exact h _ S x y (scale d) (scale_pos hd) (far_box hd' hw hp)
    (far_diameter hd hf hx hy) (far_pins hd' hx hfar) _ _
    (retained_cont N r ω j A B S d w i) (retained_depends hd' hx w) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
