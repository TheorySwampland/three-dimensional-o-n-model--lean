module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Degree.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Far

/-! In the equal-orientation contribution the two marked negative
legs only see the endpoints. They each cost B, independently of
their mutual distance. Every remote leg pays its own normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak

open Filter QFTInfra.Foundation
open Cloud (joint)
open Collision.Ring (factor factor_pos)
open Pole (tip remote)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {b : ℕ → ℝ} {d : ℕ}

theorem Windows.ne_ends (W : Windows) {x : Point 2} (hx : x ∈ W.first.region ∪ W.second.region) :
    x ≠ 0 ∧ x ≠ tip := by
  obtain ⟨hl, hh, _⟩ := W.safe x hx
  constructor
  · rintro rfl
    rw [Pi.zero_apply] at hl
    linarith only [hl, W.pos]
  · rintro rfl
    rw [Pole.tip_apply] at hh
    linarith only [hh, W.pos]

private theorem ends {u : Point 2} (hu : u ∈ [0,0] ++ replicate d tip) : u = 0 ∨ u = tip := by
  rcases List.mem_append.mp hu with hu | hu
  · exact .inl (by simpa using hu)
  exact .inr (List.eq_of_mem_replicate hu)

theorem same_factor_bound (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) {W : Windows} {B R t : ℝ} {x y : Point 2}
    (hs : Strong W Δ t B d) (hr : 10 ≤ R) (hx : x ∈ W.first.region) (hy : y ∈ W.second.region) :
    0 ≤ joint ν z ([0,0] ++ replicate d tip) ([x,y] ++ replicate d (remote R)) / factor Δ R ^ d ∧
    joint ν z ([0,0] ++ replicate d tip) ([x,y] ++ replicate d (remote R)) / factor Δ R ^ d ≤
      expense d B := by
  classical
  have hf := factor_pos Δ (by linarith only [hr] : 0 < R)
  have hm (v : Point 2) (hv : v ∈ [x,y]) : v ∈ W.first.region ∪ W.second.region := by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .inl hx
    rw [List.mem_singleton.mp hv]
    exact .inr hy
  have hd : ([0,0] ++ replicate d tip).Disjoint ([x,y] ++ replicate d (remote R)) := by
    intro u hp hn
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨h₀,h₁⟩ := W.ne_ends (hm u hn)
      exact (ends hp).elim h₀ h₁
    rw [List.eq_of_mem_replicate hn] at hp
    exact (ends hp).elim (Pole.remote_ne_zero R) (Pole.remote_ne_tip R)
  refine ⟨div_nonneg (Cloud.joint_nonneg h.toRegular hg hd) (pow_pos hf _).le, ?_⟩
  let w (u : Point 2) := if u = remote R then 16 * factor Δ R else B
  have hw : 0 ≤ w := fun _ => ite_nonneg (by positivity) hs.pos.le
  have hlocal (v) (hv : v ∈ [x,y]) : w v = B :=
    ite_eq_right (ne_remote hr (W.safe v (hm v hv)).2.2)
  have hremote : w (remote R) = 16 * factor Δ R := ite_eq_left rfl
  have he (u) (hp : u ∈ [0,0] ++ replicate d tip) (v) (hn : v ∈ [x,y] ++ replicate d (remote R)) :
      powerKernel Δ u v ≤ 1 * w v := by
    rw [one_mul]
    rcases List.mem_append.mp hn with hn | hn
    · rw [hlocal v hn]
      have hv := hs.bound v (hm v hn)
      rcases ends hp with rfl | rfl
      · exact hv.1
      exact hv.2.1
    rw [List.eq_of_mem_replicate hn, hremote]
    apply remote_power h.lower h.upper hr
    rcases ends hp with rfl | rfl <;> simp [Pole.tip_norm]
  have hj := Cloud.joint_weighted_power h hg hu hd (fun _ => 1) w (fun _ => zero_le_one) hw he
  have hl : ([0,0] ++ replicate d tip).length = d+2 := by simp
  rw [div_le_iff₀ (pow_pos hf _)]
  refine hj.trans_eq ?_
  rw [hl, List.map_const', hl, List.prod_replicate, one_pow, mul_one, List.map_append,
    List.prod_append, List.map_replicate, List.prod_replicate, hremote, List.map_cons,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
    hlocal x (by simp), hlocal y (by simp), expense, mul_pow]
  ring

theorem same_bound (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (hd : Terminal.Degree b d) (hk : 2 ≤ d)
    {ι : Type*} {L : Filter ι} {R : ι → ℝ} {x y : ι → Point 2} {W : Windows} {B : ℝ}
    (hs : Strong W Δ (b d) B d) (hr : Tendsto R L atTop)
    (hx : ∀ᶠ a in L, x a ∈ W.first.region) (hy : ∀ᶠ a in L, y a ∈ W.second.region) :
    ∀ᶠ a in L, same ν z Δ (R a) d (x a) (y a) ≤ b d * expense d B + 1/2 := by
  let P (a : ι) := replicate (d-2) tip ++ [x a,y a]
  have hl : ∀ᶠ a in L, (P a).length = d :=
    Eventually.of_forall fun a => by simp [P, Nat.sub_add_cancel hk]
  have hp : ∀ᶠ a in L, ∀ u ∈ P a, ‖u‖ ≤ 2 := by
    filter_upwards [hx, hy] with a h₁ h₂ u hu
    rcases List.mem_append.mp hu with hu | hu
    · rw [List.eq_of_mem_replicate hu, Pole.tip_norm]
      norm_num
    rcases List.mem_cons.mp hu with rfl | hu
    · exact (W.safe _ (.inl h₁)).2.2
    rw [List.mem_singleton.mp hu]
    exact (W.safe _ (.inr h₂)).2.2
  have ht := far h hg hb hr hl hp
  filter_upwards [hx, hy, hr.eventually (eventually_ge_atTop 10),
    ht.eventually_const_lt (hd.positive d le_rfl),
    (ht.mul_const (expense d B)).eventually_le_const (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 1/2))]
    with a h₁ h₂ hR h₀ he
  exact (mul_le_mul_of_nonneg_left (same_factor_bound h hg hu hs hR h₁ h₂).2 h₀.le).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak
