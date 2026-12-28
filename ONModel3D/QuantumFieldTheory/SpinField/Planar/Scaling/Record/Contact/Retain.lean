module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Hit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Geometry

/-! The unrestricted estimate on weakened free graphs suffices
for the conditional comparison on each pair of exterior prefixes.
The endpoint and volume margins are chosen before the intermediate
annular test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Filter NonGaussian Threshold Thermal.Length
open IntegerCharge.Growth.History (State)
open scoped ENNReal Classical

variable {ν : State} {V : Annulus} {N B i j : ℕ} {K d : ℝ} {z : Site}

theorem replay_of_weak (hν : IsFreeBoundaryState betaChi ν) (hB : 10 ≤ B) (hK : 0 ≤ K)
    (h : WeakHit ν B K N i z) (hs : B * (2:ℝ)^i < V.a * 2^j)
    (hv : ∀ e ∈ ends V.a V.A j z, e.1 ∈ box N ∧ e.2 ∈ box N ∧
      ∀ x ∈ box (B*2^i), z+x ∈ box N) :
    Replay ν V K N i j z (B * (2:ℝ)^i) := by
  intro P
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hK (Finset.sum_nonneg fun _ _ => Table.read_nonneg ..))).mp
  rw [Table.read_scale _ _ (clock_pos hν i).le,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => mul_nonneg hK (Table.read_nonneg ..))]
  simp_rw [Table.read_scale _ _ hK,mark_row]
  rw [hit_row,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm]
  rw [mul_left_comm (ENNReal.ofReal (clock ν i)),mul_left_comm (ENNReal.ofReal K)]
  apply mul_le_mul_right
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨ha,hb,ht⟩ := hv e he
  have hr : around z (B*2^i) ⊆ box N := by
    intro x hx
    obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hx
    exact ht a ha'
  have hy : around z (10*2^i) ⊆ box N := by
    intro x hx
    exact hr (around_mem.mpr ((around_mem.mp hx).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hB))))
  obtain ⟨_,hs₁,hs₂⟩ := Finset.mem_filter.mp he
  exact endpoint hB h hr hy ha hb (hs.trans_le hs₁.1) (hs.trans_le hs₂.1) P

theorem retain (hν : IsFreeBoundaryState betaChi ν) (hB : 10 ≤ B) (hK : 0 ≤ K)
    (h : TimeBound ν B K) (hm : (B:ℝ) < V.a * 2^V.L) :
    Retain ν V B K := by
  intro i j hij
  have ha := pos_of_mul_pos_left (zero_lt_one.trans_le V.room) (by positivity)
  have hs : B * (2:ℝ)^i < V.a * 2^j := by
    refine (mul_lt_mul_of_pos_right hm (by positivity : 0 < (2:ℝ)^i)).trans_le ?_
    rw [mul_assoc,← pow_add,add_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hij) ha.le
  filter_upwards [h i,Arrival.room V.a V.A j (B*2^i)] with N hn hh z
  exact replay_of_weak hν hB hK (hn z) hs (hh z)

theorem enlarge (hc : InteriorMass ν V d) (B : ℕ) :
    ∃ W : Annulus, 20 ≤ W.a * 2^W.L ∧ (B:ℝ) < W.a * 2^W.L ∧ InteriorMass ν W d := by
  have ha := pos_of_mul_pos_left (zero_lt_one.trans_le V.room) (by positivity)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (((B:ℝ)+20) / V.a) one_lt_two
  have ht : (B:ℝ)+20 < V.a * 2^(V.L+k) :=
    ((div_lt_iff₀' ha).mp hk).trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ one_le_two (Nat.le_add_left ..)) ha.le)
  have hl : 20 ≤ V.a * 2^(V.L+k) := by linarith only [ht,Nat.cast_nonneg (α := ℝ) B]
  refine ⟨⟨V.C,V.a,V.A,V.L+k,(by norm_num : (1:ℝ) ≤ 20).trans hl⟩,hl,?_,?_⟩
  · exact (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 20)).trans ht
  intro j hj
  exact hc j ((Nat.le_add_right V.L k).trans hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
