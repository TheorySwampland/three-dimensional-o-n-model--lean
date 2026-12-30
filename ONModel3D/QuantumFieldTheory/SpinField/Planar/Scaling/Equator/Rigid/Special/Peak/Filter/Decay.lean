module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A bound for every limiting mirror on a grid yields a uniform
bound over all intermediate integer mirrors. The wall price is then
small with any strictly smaller exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Filter Set NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Shell (mirror)
open scoped Topology

variable {ν : Grid.Law} {u : Ultrafilter ℕ} {s : ℕ → ℝ}
    {L B p d A U : ℝ} {X : ℕ → Observable}

/-- A power estimate for the limiting norms, including moving mirror heights. -/
def Decay (ν : Grid.Law) (u : Ultrafilter ℕ) (s : ℕ → ℝ) (L p A : ℝ)
    (X : ℕ → Observable) : Prop :=
  ∀ t ≥ L, ∀ q : ℕ → ℕ, Tendsto (fun i => (q i:ℝ)/⌊s i⌋₊) u (𝓝 t) →
    ∃ y : ℝ, Tendsto (fun i => mirror ν (X i) (q i)) u (𝓝 y) ∧ y ≤ A*(1/t)^p

theorem choice_eventually {α : Type*} [Nonempty α] {R : ℕ → α → Prop}
    (h : ∀ᶠ n in u, ∃ a, R n a) : ∃ f : ℕ → α, ∀ᶠ n in u, R n (f n) := by
  classical
  let f (n : ℕ) := if h : ∃ a, R n a then h.choose else Classical.ofNonempty
  refine ⟨f,h.mono fun n hn => ?_⟩
  rw [show f n = hn.choose from dite_eq_left hn]
  exact hn.choose_spec

private theorem ratio {r : ℝ} {q h : ℕ} (hr : 2 ≤ r) (hB : 0 < B)
    (hq : 2*(h*⌊r⌋₊) ≤ q) (hq' : q ≤ ⌊B*r⌋₊) :
    (q:ℝ)/⌊r⌋₊ ∈ Icc (2*(h:ℝ)) (2*B) := by
  have hr' : (1:ℝ) ≤ ⌊r⌋₊ := by
    exact_mod_cast (Nat.le_floor (by norm_num; linarith only [hr]) : 1 ≤ ⌊r⌋₊)
  have ht : (0:ℝ) < ⌊r⌋₊ := zero_lt_one.trans_le hr'
  rw [mem_Icc, le_div_iff₀ ht, div_le_iff₀ ht, mul_assoc]
  refine ⟨by exact_mod_cast hq, ?_⟩
  have h₁ : (q:ℝ) ≤ B*r :=
    (Nat.cast_le.mpr hq').trans (Nat.floor_le (mul_nonneg hB.le (by linarith)))
  have h₂ : r ≤ 2*(⌊r⌋₊:ℝ) := by linarith only [hr',Nat.lt_floor_add_one r]
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ hB.le).trans_eq (by ring))

theorem Decay.uniform (h : Decay ν u s L p A X) (hs : Tendsto s u atTop)
    (hL : 0 < L) (hp : 0 ≤ p) (hA : 0 ≤ A) {k : ℕ} (hk : L ≤ 2*k)
    (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, ∀ q : ℕ, 2*(k*⌊s i⌋₊) ≤ q → q ≤ ⌊B*s i⌋₊ →
      mirror ν (X i) q ≤ A*(s i/q)^p + ε := by
  by_contra hf
  have hn := Ultrafilter.eventually_not.mpr hf
  push Not at hn
  obtain ⟨q,hq⟩ := choice_eventually hn
  let f (i : ℕ) : ℝ := (q i:ℝ)/⌊s i⌋₊
  have hm : Icc (2*(k:ℝ)) (2*B) ∈ u.map f := by
    apply Ultrafilter.mem_map.mpr
    filter_upwards [hq,hs.eventually_ge_atTop 2] with i hi hi'
    exact ratio hi' hB hi.1 hi.2.1
  obtain ⟨t,ht,hl⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  have ht' := hL.trans_le (hk.trans ht.1)
  have hlim : Tendsto f u (𝓝 t) := hl
  obtain ⟨y,hy,hy'⟩ := h t (hk.trans ht.1) q hlim
  have hc := (((tendsto_const_nhds (x := (1:ℝ))).div hlim ht'.ne').rpow_const
    (p := p) (Or.inl (one_div_pos.mpr ht').ne')).const_mul A
  have he : A*(1/t)^p + ε ≤ y := by
    refine le_of_tendsto_of_tendsto (hc.add_const ε) hy ?_
    filter_upwards [hq,hs.eventually_ge_atTop 0] with i hi hi'
    refine le_trans ?_ hi.2.2.le
    change A * (1 / ((q i:ℝ)/⌊s i⌋₊))^p + ε ≤ _
    rw [one_div, inv_div]
    gcongr
    exact Nat.floor_le hi'
  exact (not_lt_of_ge he) (hy'.trans_lt (lt_add_of_pos_right _ hε))

private theorem small_component {C W y : ℝ} {h : ℕ}
    (hB : 0 < B) (hC : 0 < C) (hw : W ≤ U)
    (hy : y ≤ C * (((h:ℝ)^p * W + A) * B^(-p) + B^(-p))) :
    y ≤ C * (((h:ℝ)^p * U + A + 1) * B^(-p)) := by
  rw [add_mul, one_mul]
  exact hy.trans (by gcongr)

theorem decay_small (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : Tendsto s u atTop) (hL : 0 < L) (hp : 0 ≤ p) (hd : d < p)
    (hA : 0 ≤ A) (U : ℝ) :
    ∀ᶠ B : ℝ in atTop, ∀ V : ℕ → Fin 3 → Observable,
      (∀ᶠ i in u, (∀ j, Reading ν (s i) (V i j)) ∧ m (s i) (V i) ≤ U) →
      (∀ j, Decay ν u s L p A (fun i => V i j)) →
      ∀ᶠ i in u, m (B*s i) (V i) ≤ B^(-d) := by
  obtain ⟨C,hC,hc⟩ := bridge hν ht hp
  obtain ⟨k,hk⟩ := exists_nat_gt L
  have hk' : 0 < k := Nat.cast_pos.mp (hL.trans hk)
  have h₂ : L ≤ 2*k := by linarith only [hk,hL]
  let G := (k:ℝ)^p * U + A + 1
  filter_upwards [eventually_ge_atTop (2*(k:ℝ)),
    (tendsto_rpow_atTop (sub_pos.mpr hd)).eventually_ge_atTop (3*C*G)] with B hB hB'
  have hB₀ := hL.trans_le (h₂.trans hB)
  intro V hv hV
  have hu := eventually_all.mpr fun j =>
    (hV j).uniform hs hL hp hA h₂ hB₀ (Real.rpow_pos_of_pos hB₀ (-p))
  filter_upwards [hv,hu,hs.eventually hc] with i hi hi' hc'
  have hw (j : Fin 3) : prediction (V i j) ⌊B*s i⌋₊ ≤ C*(G*B^(-p)) :=
    small_component hB₀ hC ((prediction_le_m _ _ j).trans hi.2)
      (hc' _ (hi.1 j) k hk' B hB A _ hA (by positivity) (hi' j))
  calc
    _ ≤ ∑ _ : Fin 3, C*(G*B^(-p)) := Finset.sum_le_sum fun j _ => hw j
    _ = 3*C*G*B^(-p) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]; ring
    _ ≤ B^(p-d)*B^(-p) := mul_le_mul_of_nonneg_right hB' (by positivity)
    _ = _ := by rw [← Real.rpow_add hB₀, show p-d + -p = -d by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
