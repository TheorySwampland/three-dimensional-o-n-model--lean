module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Cube
import Mathlib.Tactic.Positivity

/-! Vanishing response per unit volume forces the limiting gradient
to vanish. Fixing the proxy before the volume limit keeps the overlap
constant independent of the growing window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk

open Reference Reading Fisher Erase Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} (Q : Sample B q) (hk : K.push q = q)
    (a d : A) (f : ∀ n : ℕ, (↥(box n) → A) → ℝ) {κ : ℝ} {v : Hilbert q}

theorem estimate (hp : Private K) (hκ : 0 < κ) (hu : κ ≤ 1) (hl : Floor K κ)
    (hq : Homogeneous q) {m n : ℕ} (hm : m ≤ n) :
    κ^2 / (1+κ^2) * ‖vector a d (f n) q‖^2 - ‖vector a d (f m) q - vector a d (f n) q‖^2 ≤
      2 * (offsets (box m ∪ K.cell)).card * cube Q hk (f n) := by
  rw [vector_sq a d _ Q.positive,vector_sub a d _ _ Q.positive]
  exact compare a d (f m) (f n) (cover hm) (cover le_rfl) Q hk hp hκ hu hl hq
    (inside hm) (inside le_rfl) (middle_positive n)

theorem eliminate (hp : Private K) (hq : Homogeneous q)
    (hv : Tendsto (fun n => vector a d (f n) q) atTop (𝓝 v))
    (hz : Tendsto (fun n => cube Q hk (f n)) atTop (𝓝 0)) : v = 0 := by
  obtain ⟨κ,hκ,hu,hl⟩ := floor K
  have he (m : ℕ) : κ^2 / (1+κ^2) * ‖v‖^2 ≤ ‖vector a d (f m) q - v‖^2 := by
    have h := le_of_tendsto_of_tendsto (((hv.norm.pow 2).const_mul (κ^2 / (1+κ^2))).sub
      (((tendsto_const_nhds (x := vector a d (f m) q)).sub hv).norm.pow 2))
      (hz.const_mul (2 * ((offsets (box m ∪ K.cell)).card : ℝ)))
      ((eventually_ge_atTop m).mono fun n hn => estimate Q hk a d f hp hκ hu.le hl hq hn)
    rw [mul_zero,sub_nonpos] at h
    exact h
  have hh := ge_of_tendsto ((hv.sub (tendsto_const_nhds (x := v))).norm.pow 2)
    (Eventually.of_forall he)
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh
  by_contra hn
  exact (not_lt_of_ge hh) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk
