module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Degree.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Same
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Pair

/-! For equal orientations the local legs meet only the two endpoints.
The remote column tends to the unit reading along the selected filter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair

open Filter Collision QFTInfra.Foundation
open Return (Tail)
open Collision.Ring (factor)
open Pole (tip remote)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {Γ : Ring.Gauge} {U : Tail} {q : Cycle} {d : ℕ}

theorem same_factor_bound_at (h : SampleAt ν S z μ Γ U) {W : Peak.Windows} {B R t : ℝ} {x y : Point 2}
    (hs : Peak.StrongAt W Γ t B d) (hr : 10 ≤ R) (hb : RemoteBound Γ R)
    (hx : x ∈ W.first.region) (hy : y ∈ W.second.region) :
    0 ≤ joint U ν z ([0,0] ++ replicate d tip) ([x,y] ++ replicate d (remote R)) / Γ.radial R ^ d ∧
    joint U ν z ([0,0] ++ replicate d tip) ([x,y] ++ replicate d (remote R)) / Γ.radial R ^ d ≤
      Peak.expense d B := by
  classical
  have hf := Γ.positive (by linarith only [hr] : 0 < R)
  have hm (v : Point 2) (hv : v ∈ [x,y]) : v ∈ W.first.region ∪ W.second.region := by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .inl hx
    rw [List.mem_singleton.mp hv]
    exact .inr hy
  have hd : ([0,0] ++ replicate d tip).Disjoint ([x,y] ++ replicate d (remote R)) := by
    intro u hp hn
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨h₀,h₁⟩ := W.ne_ends (hm u hn)
      exact (Peak.ends hp).elim h₀ h₁
    rw [List.eq_of_mem_replicate hn] at hp
    exact (Peak.ends hp).elim (Pole.remote_ne_zero R) (Pole.remote_ne_tip R)
  refine ⟨div_nonneg (joint_nonneg_sep U h.toSeparatedBound hd) (pow_pos hf _).le, ?_⟩
  let w (u : Point 2) := if u = remote R then 16 * Γ.radial R else B
  have hw : 0 ≤ w := fun _ => ite_nonneg (by positivity) hs.pos.le
  have hlocal (v) (hv : v ∈ [x,y]) : w v = B :=
    ite_eq_right (Peak.ne_remote hr (W.safe v (hm v hv)).2.2)
  have hremote : w (remote R) = 16 * Γ.radial R := ite_eq_left rfl
  have he (u) (hp : u ∈ [0,0] ++ replicate d tip) (v) (hn : v ∈ [x,y] ++ replicate d (remote R)) :
      reading μ 1 u v ≤ 1 * w v := by
    have huv : u ≠ v := by
      rintro rfl
      exact hd hp hn
    rw [← h.pair huv, one_mul]
    rcases List.mem_append.mp hn with hn | hn
    · rw [hlocal v hn]
      have hv := hs.bound v (hm v hn)
      rcases Peak.ends hp with rfl | rfl
      · exact hv.1
      exact hv.2.1
    rw [List.eq_of_mem_replicate hn, hremote]
    apply hb
    rcases Peak.ends hp with rfl | rfl <;> simp [Pole.tip_norm]
  have hj := joint_weighted_power_sep h.toSnapshot hd (fun _ => 1) w (fun _ => zero_le_one) hw he
  have hl : ([0,0] ++ replicate d tip).length = d+2 := by simp
  rw [div_le_iff₀ (pow_pos hf _)]
  refine hj.trans_eq ?_
  rw [hl, List.map_const', hl, List.prod_replicate, one_pow, mul_one, List.map_append,
    List.prod_append, List.map_replicate, List.prod_replicate, hremote, List.map_cons,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
    hlocal x (by simp), hlocal y (by simp), Peak.expense, mul_pow]
  ring

theorem same_bound_at (h : SelectedAt ν S z μ Γ q) (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d)
    {ι : Type*} {L : Filter ι} {R : ι → ℝ} {x y : ι → Point 2} {W : Peak.Windows} {B : ℝ}
    (hs : Peak.StrongAt W Γ (unitReading μ d) B d) (hr : Tendsto R L q.far)
    (hx : ∀ᶠ a in L, x a ∈ W.first.region) (hy : ∀ᶠ a in L, y a ∈ W.second.region) :
    ∀ᶠ a in L, sameAt q.main ν z Γ (R a) d (x a) (y a) ≤ unitReading μ d * Peak.expense d B + 1/2 := by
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
  have ht := far_at h hr hl hp
  filter_upwards [hx, hy, hr.eventually (bounded_remote h),
    (hr.mono_right q.far_le).eventually (eventually_ge_atTop 10),
    ht.eventually_const_lt (hd.positive d le_rfl),
    (ht.mul_const (Peak.expense d B)).eventually_le_const (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 1/2))]
    with a h₁ h₂ hb hR h₀ he
  exact (mul_le_mul_of_nonneg_left (same_factor_bound_at h.toSampleAt hs hR hb h₁ h₂).2
    h₀.le).trans he

theorem same_factor_bound (h : Sample ν S z μ Δ U) {W : Peak.Windows} {B R t : ℝ} {x y : Point 2}
    (hs : Peak.Strong W Δ t B d) (hr : 10 ≤ R) (hx : x ∈ W.first.region) (hy : y ∈ W.second.region) :
    0 ≤ joint U ν z ([0,0] ++ replicate d tip) ([x,y] ++ replicate d (remote R)) / factor Δ R ^ d ∧
    joint U ν z ([0,0] ++ replicate d tip) ([x,y] ++ replicate d (remote R)) / factor Δ R ^ d ≤
      Peak.expense d B :=
  same_factor_bound_at h.general hs.general hr (bounded_power h.toRegular hr) hx hy

theorem same_bound (h : Selected ν S z μ Δ q) (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d)
    {ι : Type*} {L : Filter ι} {R : ι → ℝ} {x y : ι → Point 2} {W : Peak.Windows} {B : ℝ}
    (hs : Peak.Strong W Δ (unitReading μ d) B d) (hr : Tendsto R L q.far)
    (hx : ∀ᶠ a in L, x a ∈ W.first.region) (hy : ∀ᶠ a in L, y a ∈ W.second.region) :
    ∀ᶠ a in L, same q.main ν z Δ (R a) d (x a) (y a) ≤ unitReading μ d * Peak.expense d B + 1/2 := by
  simpa only [same_power] using same_bound_at h.general hd hk hs.general hr hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair
