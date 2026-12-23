module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Support

/-! Only genuine lattice steps carry arrival mass. A parent entrance therefore lies next to a vertex outside the stopping box, so the active vertex stays away from the observation panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open Bridge Threshold
open Bridge.Prediction (region mem_region)
open scoped ENNReal Topology Classical

section
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {g : Bridge.Graph I E} {q : I → ℝ}
  {a i j : I} {u : List I}

theorem arrival_gap (h : g.jump i j = 0) (F : Bridge.History I → ℝ≥0∞) :
    arrival g q a j (u ++ [i]) F = 0 := by
  unfold arrival
  split
  · rename_i hh
    have ht : ((u ++ [i]) ++ [j]).tail = (u ++ [i]).tail ++ [j] := by
      cases u <;> rfl
    have hf : finish a (u ++ [i]).tail = i := by
      cases u with
      | nil =>
        have : i = a := by simpa using hh
        exact this.symm
      | cons b w => rw [List.cons_append,List.tail_cons,finish_append]; rfl
    rw [ht,run_append,hf]
    have hz (F : Bridge.History I → ℝ≥0∞) : run g i [j] F = fun _ => 0 := by
      funext t
      rw [run_cons,h,ENNReal.ofReal_zero,zero_mul]
    rw [hz,run_zero,ENNReal.zero_div]
  rfl

theorem arrival_start (h : a ≠ j) (F : Bridge.History I → ℝ≥0∞) :
    arrival g q a j [] F = 0 := by
  rw [arrival,ite_eq_right]
  intro he
  exact h (Option.some.inj he).symm
end

variable {Λ : Finset Site} {z : Long.Stage Λ} {f g : z.Reading} {K : ℝ} {M v : ℕ}

/-- An arrival with positive mass comes from a neighbour that was not yet hit. -/
def Near (z : Long.Stage Λ) (x : ↥Λ) (j : ↥Λ) : Prop :=
  ∃ i : ↥Λ, ¬z.hit x i ∧ ‖j.val-i.val‖ = 1

theorem sum_near (hs : ∀ x ∈ z.ends, ¬z.hit x z.start)
    (h : ∀ x ∈ z.ends, ∀ e q, z.Fresh x q → Near z x e.val.2 → f x e q ≤ g x e q) :
    z.sum f ≤ z.sum g := by
  refine Finset.sum_le_sum fun i _ => tsum_le_tsum fun e => ?_
  have hx := Stage.pick_mem i
  by_cases hn : Near z (z.pick i) e.val.2
  · exact arrival_mono _ (q := 1) (by exact zero_le_one)
      fun t ht ht' hu => h _ hx e (t 0)
        ⟨ht,ht',fun j hj => hu j (fun hm => e.property.2.1 j hm hj)⟩ hn
  refine le_of_eq_of_le ?_ zero_le
  rcases List.eq_nil_or_concat e.val.1 with hw|⟨w,b,hw⟩
  · rw [hw]
    refine arrival_start (fun he => hs _ hx ?_) _
    rw [he]
    exact e.property.1
  rw [List.concat_eq_append] at hw
  rw [hw]
  refine arrival_gap (by_contra fun hj => hn ?_) _
  have hb : ¬z.hit (z.pick i) b := e.property.2.1 b (by rw [hw]; simp)
  refine ⟨b,hb,?_⟩
  obtain ⟨k,hk|hk⟩ := freeGraph_jump betaChi_pos.le Λ hj
  · rw [hk,add_sub_cancel_left,Pi.norm_single,norm_one]
  rw [norm_sub_rev,hk,add_sub_cancel_left,Pi.norm_single,norm_one]

theorem near_outside {x j i : Site} (hK : (M:ℝ)+2 ≤ K) (h : ¬enlarged K v x i)
    (hj : ‖j-i‖ = 1) : j ∉ region x (M*2^v) := by
  intro hm
  apply h
  intro k
  have h₁ := (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mp (mem_region.mp hm) k
  have h₂ := inside_cell v x k
  have h₃ : |((j k:ℝ)-i k)| ≤ 1 := by
    have hn := norm_le_pi_norm (j-i) k
    rw [hj,Pi.sub_apply,Int.norm_eq_abs,Int.cast_sub] at hn
    exact hn
  have h₄ : |((j k:ℝ)-x k)| ≤ M*2^v := by
    have hc : |(j-x) k| ≤ ((M*2^v:ℕ):ℤ) := abs_le.mpr h₁
    have hr : ((|(j-x) k| : ℤ):ℝ) ≤ (((M*2^v:ℕ):ℤ):ℝ) := by exact_mod_cast hc
    simpa using hr
  have hp : (1:ℝ) ≤ 2^v := one_le_pow₀ (by norm_num)
  change |(i k:ℝ) - center v x k| ≤ K*2^v
  change |(x k:ℝ) - center v x k| ≤ 2^v/2 at h₂
  rw [abs_le] at *
  have hm := mul_le_mul_of_nonneg_right hK (by positivity : (0:ℝ) ≤ 2^v)
  constructor <;> linarith only [h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,hp,hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
