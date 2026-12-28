module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Replay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Occupation

/-! The unrestricted one-bridge hit estimate is a consequence of
prefix replacement with the constant test and the ordinary growth
history. The same statistics estimate the changed bridge later. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Filter NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)

@[expose] def Retain (ν : State) (V : Annulus) (B : ℕ) (K : ℝ) : Prop :=
  ∀ i j, i + V.L ≤ j → ∀ᶠ N in atTop, ∀ z : Site, Replay ν V K N i j z (B * (2:ℝ)^i)

variable {ν : State} {V : Annulus} {p A K U : ℝ} {i j N B : ℕ}

theorem space (hm : 20 ≤ V.a * 2^V.L) (hi : i + V.L ≤ j) :
    20 * (↑(2^i:ℕ):ℝ) ≤ V.a * 2^j := by
  have ha : 0 < V.a := pos_of_mul_pos_left (zero_lt_one.trans_le V.room) (by positivity)
  rw [Nat.cast_pow,Nat.cast_two]
  calc
    _ ≤ V.a * 2^V.L * 2^i := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = V.a * 2^(i+V.L) := by rw [add_comm,pow_add,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hi) ha.le

theorem hit_estimate (hν : IsFreeBoundaryState betaChi ν)
    (hm : 20 ≤ V.a * 2^V.L) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hi : i + V.L ≤ j) (ho : Occupation ν V U N j)
    (hr : ∀ z, Replay ν V K N i j z (B * (2:ℝ)^i)) :
    Hits ν V (K * 21^3 * U) N i j := by
  intro z _
  have hv := hr z (fun _ => True)
  simp only [and_true,ordinary_hit hν] at hv
  have he (x : Site) (hx : x ∈ around z (10*2^i)) :
      (marked ν N j x).read (Admitted V j z) ≤ U * amplitude ν (2^j) :=
    ((marked ν N j x).read_le fun _ hu => nearby_of_admitted hu hx (space hm hi)).trans (ho x)
  have hh := hv.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ he) hK)
  rw [nsmul_eq_mul,around_card] at hh
  have hc : ((box (10*2^i)).card : ℝ) ≤ 21^3 * ((2:ℝ)^i)^3 := by
    have h := cube_upper 10 (t := 2^i) (one_le_pow₀ one_le_two)
    norm_num at h
    norm_num
    exact h
  have hq := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (mul_nonneg hU (amplitude_pos hν _).le)) hK)
  have hp := axial_pos hν (2^j)
  rw [clock,← mul_div_assoc,div_le_iff₀ hp] at hq
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2:ℝ)^i)^3)
  convert hq using 1 <;> ring

theorem single (hν : IsFreeBoundaryState betaChi ν)
    (hm : 20 ≤ V.a * 2^V.L) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hr : Retain ν V B K) (ho : ∀ j ≥ V.L, ∀ᶠ N in atTop, Occupation ν V U N j) :
    Single ν V (K * 21^3 * U) := by
  intro i j hi
  filter_upwards [hr i j hi,ho j (by omega)] with N hr' ho'
  exact hit_estimate hν hm hK hU hi ho' hr'

theorem weight_comparison (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hm : 20 ≤ V.a * 2^V.L) (hK : 0 ≤ K) (hr : Retain ν V B K)
    {d : ℝ} (hd : 0 < d) (hc : Cross ν V d) :
    ∃ M : ℝ, 0 < M ∧ ∀ i j : ℕ, i ≤ j → Axis.volumeWeight ν i ≤ M * Axis.volumeWeight ν j := by
  obtain ⟨U,hU,ho⟩ := occupation hν hp hA hg hm
  exact comparison hν hd hc (single hν hm hK hU.le hr ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
