module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom.Read
import Mathlib.Tactic.FinCases

/-! Choose the window width separately at each separated four-tuple.
The choice can always be made small enough for both centers to converge,
without requiring a uniform kernel estimate near the coincidence locus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom

open Critical Critical.Interaction Filter MeasureTheory Metric QFTInfra.Foundation
open Collision (Concentrates DoubleCollision)
open Collision.Split (bump bump_at concentrates_of_bumps)
open scoped Topology

variable {σ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2}
  {a b : Point 2} {q : ℕ → Config 2 4} {k : ℕ → ℕ}

theorem moving_bump {x : ℕ → Point 2}
    (hx : Tendsto x atTop (𝓝 a)) (hk : Tendsto k atTop atTop) :
    Concentrates (fun i => bump (x i) (k i)) a := by
  have ht : Tendsto (fun i => Rotation.radius (k i) + dist (x i) a) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, dist_self, add_zero] using
      (Rotation.radius_tendsto.comp hk).add (hx.dist (tendsto_const_nhds (x := a)))
  apply concentrates_of_bumps ht
  intro i
  have hb := bump_at (x i) (k i)
  refine ⟨hb.nonneg, hb.mass, fun y hy => ?_⟩
  exact mem_closedBall.mpr ((dist_triangle _ (x i) _).trans
    (add_le_add_left (mem_closedBall.mp (hb.support hy)) _))

theorem sample_zero (hm : RepresentsMoments σ M) (hd : DoubleCollision σ)
    (hab : a ≠ b) (h₀ : Tendsto (fun i => q i 0) atTop (𝓝 a))
    (h₁ : Tendsto (fun i => q i 1) atTop (𝓝 b))
    (h₂ : Tendsto (fun i => q i 2) atTop (𝓝 b))
    (h₃ : Tendsto (fun i => q i 3) atTop (𝓝 a)) (hk : Tendsto k atTop atTop) :
    Tendsto (fun i => sample σ (q i) (k i)) atTop (𝓝 0) := by
  let f : Fin 2 → ℕ → RealTest := ![fun i => bump (q i 0) (k i),fun i => bump (q i 3) (k i)]
  let g : Fin 2 → ℕ → RealTest := ![fun i => bump (q i 2) (k i),fun i => bump (q i 1) (k i)]
  have hf (j : Fin 2) : Concentrates (f j) a := by
    fin_cases j
    · exact moving_bump h₀ hk
    · exact moving_bump h₃ hk
  have hg (j : Fin 2) : Concentrates (g j) b := by
    fin_cases j
    · exact moving_bump h₂ hk
    · exact moving_bump h₁ hk
  have ht := ((Complex.continuous_re.tendsto _).comp (mixed hm hd hab f g hf hg)).div_const 4
  rw [Complex.ofReal_zero, Complex.zero_re, zero_div] at ht
  refine ht.congr fun i => ?_
  have he : (fun j => f j i) = ![bump (q i 0) (k i),bump (q i 3) (k i)] := by
    funext j; fin_cases j <;> rfl
  have he' : (fun j => g j i) = ![bump (q i 2) (k i),bump (q i 1) (k i)] := by
    funext j; fin_cases j <;> rfl
  simp only [Function.comp_apply, he, he', sample]

theorem raw_zero (hm : RepresentsMoments σ M) (hk : RepresentsSeparated M K)
    (hd : DoubleCollision σ) (hab : a ≠ b) (hq : ∀ i, Function.Injective (q i))
    (h₀ : Tendsto (fun i => q i 0) atTop (𝓝 a))
    (h₁ : Tendsto (fun i => q i 1) atTop (𝓝 b))
    (h₂ : Tendsto (fun i => q i 2) atTop (𝓝 b))
    (h₃ : Tendsto (fun i => q i 3) atTop (𝓝 a)) :
    Tendsto (fun i => raw (K 4) (q i)) atTop (𝓝 0) := by
  let ε (i : ℕ) : ℝ := 1 / (i+1 : ℝ)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hchoose (i : ℕ) : ∃ k : ℕ, i ≤ k ∧
      dist (sample σ (q i) k) (raw (K 4) (q i)) < ε i :=
    ((eventually_ge_atTop i).and ((fixed hm hk (hq i)).eventually
      (ball_mem_nhds _ (by unfold ε; positivity)))).exists
  choose k hle hdist using hchoose
  have hzero := sample_zero hm hd hab h₀ h₁ h₂ h₃ (tendsto_atTop_mono hle tendsto_id)
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [Metric.tendsto_nhds.mp hzero _ (half_pos hδ),
    hε.eventually_lt_const (half_pos hδ)] with i hi he
  have ht := dist_triangle (raw (K 4) (q i)) (sample σ (q i) (k i)) 0
  rw [dist_comm _ (sample σ (q i) (k i))] at ht
  linarith only [ht,hdist i,hi,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom
