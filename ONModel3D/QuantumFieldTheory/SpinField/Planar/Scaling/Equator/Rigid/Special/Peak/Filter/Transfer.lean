module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross

/-! Transfer a decay estimate on parallel mirrors to a larger free wall.
The first mirror and the wall multiplier are chosen after the constants.
A uniform additive error passes through the transfer unchanged in order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Filter NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Shell (mirror)

variable {ν : Grid.Law} {p : ℝ}

/-- A mirror estimate starting at a fixed multiple of the first wall. -/
def Bridge (ν : Grid.Law) (p C s : ℝ) : Prop :=
  ∀ X, Reading ν s X → ∀ h : ℕ, 0 < h → ∀ B : ℝ, 2*h ≤ B →
    ∀ D E : ℝ, 0 ≤ D → 0 ≤ E →
    (∀ q : ℕ, 2*(h*⌊s⌋₊) ≤ q → q ≤ ⌊B*s⌋₊ → mirror ν X q ≤ D * (s/q)^p + E) →
    prediction X ⌊B*s⌋₊ ≤ C * (((h:ℝ)^p * prediction X ⌊s⌋₊ + D) * B^(-p) + E)

private theorem weight {s q L D E y : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hq : 0 < q) (hL : q ≤ L) (hE : 0 ≤ E) (hy : y ≤ D*(s/q)^p + E) :
    q^p*y ≤ D*s^p + E*L^p := by
  calc
    _ ≤ q^p * (D*(s/q)^p + E) := mul_le_mul_of_nonneg_left hy (by positivity)
    _ = D*s^p + E*q^p := by
      rw [Real.div_rpow hs hq.le]
      have := Real.rpow_pos_of_pos hq p
      field_simp
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hq.le hL hp) hE)

private theorem restore {r s h B L U K A D E X : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hrs : r ≤ s) (hh : 0 ≤ h) (hB : 0 < B)
    (hL : 0 < L) (hl : B*s ≤ 2*L) (hK : 0 < K) (hA : 0 < A)
    (hU : 0 ≤ U) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hx : L^p*X ≤ K*((h*r)^p*(A*U) + (D*s^p + E*L^p))) :
    X ≤ K * ((A+1)*2^p+1) * ((h^p*U+D)*B^(-p)+E) := by
  have hs := hr.trans hrs
  have hl' : (s/L)^p ≤ 2^p*B^(-p) := by
    rw [Real.rpow_neg hB.le, ← div_eq_mul_inv, ← Real.div_rpow (by norm_num) hB.le]
    exact Real.rpow_le_rpow (by positivity) ((div_le_div_iff₀ hL hB).mpr
      ((mul_comm s B).trans_le hl)) hp
  have h₁ : h^p*(A*U)+D ≤ (A+1)*(h^p*U+D) := by
    nlinarith only [mul_nonneg hA.le hD, mul_nonneg (Real.rpow_nonneg hh p) hU]
  have h₂ : 0 < (A+1)*2^p := by positivity
  calc
    X ≤ K * ((h^p*(A*U)+D)*(s/L)^p+E) := by
      apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hL p)
      refine hx.trans ?_
      calc
        _ ≤ K*((h*s)^p*(A*U) + (D*s^p + E*L^p)) := by gcongr
        _ = _ := by
          rw [Real.mul_rpow hh hs, Real.div_rpow hs hL.le]
          have := Real.rpow_pos_of_pos hL p
          field_simp
          ring
    _ ≤ K * ((A+1)*(h^p*U+D)*(2^p*B^(-p))+E) := by gcongr
    _ = K * ((A+1)*2^p*((h^p*U+D)*B^(-p))+E) := by ring
    _ ≤ _ := by
      rw [mul_assoc K, mul_add ((A+1)*2^p+1)]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
        (le_mul_of_one_le_left hE (le_add_of_nonneg_left h₂.le))) hK.le

theorem bridge (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hp : 0 ≤ p) : ∃ C > (0:ℝ), ∀ᶠ s in atTop, Bridge ν p C s := by
  obtain ⟨K,hK,hk⟩ := Shell.transfers hν ht hp
  obtain ⟨A,hA,ha⟩ := predictionComparison ht
  obtain ⟨n,hn⟩ := eventually_atTop.mp hk
  refine ⟨K * ((A+1)*2^p+1), by positivity, ?_⟩
  have ht' : Tendsto (fun s : ℝ => ⌊s⌋₊) atTop atTop := tendsto_nat_floor_atTop
  filter_upwards [ht'.eventually ha, ht'.eventually_ge_atTop n,
    ht'.eventually_gt_atTop 0, eventually_gt_atTop 0] with s ha' hn' hr hs
  intro X hX h hh B hB D E hD hE hmirror
  let r := ⌊s⌋₊
  let L := ⌊B*s⌋₊
  have hB' : 0 < B := lt_of_lt_of_le (by positivity : (0:ℝ) < 2*h) hB
  have hr' : (r:ℝ) ≤ s := Nat.floor_le hs.le
  have h₁ : r ≤ h*r := Nat.le_mul_of_pos_left _ hh
  have h₂ : 2*(h*r) ≤ L := by
    apply Nat.le_floor
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul hB hr' (Nat.cast_nonneg _) hB'.le
  have hL : 0 < L := by omega
  have hl : B*s ≤ 2*(L:ℝ) := by
    have : (1:ℝ) ≤ L := by exact_mod_cast hL
    linarith only [this, show B*s < (L:ℝ)+1 from Nat.lt_floor_add_one _]
  have hu := ha' X hX.bounded hX.support (h*r) h₁
  have hv := hn (h*r) (hn'.trans h₁) L h₂ X hX.bounded (dependsOn_box_mono h₁ hX.support)
    (D*s^p+E*(L:ℝ)^p) (by positivity) (fun q hq hq' =>
      weight hp hs.le (Nat.cast_pos.mpr (by omega : 0 < q)) (Nat.cast_le.mpr hq') hE
        (hmirror q hq hq'))
  refine restore hp (Nat.cast_nonneg r) hr' (Nat.cast_nonneg h) hB' (Nat.cast_pos.mpr hL)
    hl hK hA (prediction_nonneg X r) hD hE ?_
  rw [Nat.cast_mul] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hu (by positivity)) le_rfl) hK.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
