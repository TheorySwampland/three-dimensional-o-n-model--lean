module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Sum

/-! The reference allowance uses the actual physical separation.
Its polynomial growth is fixed at degree two in both positions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical NonGaussian Cover
open Thermal.Dose.Transport (magnet magnet_pos)

variable {ν : Law} {a : Spacing} {J H n m M : ℕ} {x : Fin n → Site}
    {A D K Q h : ℝ}

theorem Magnetic.both (g : Magnetic ν A) (p : Layout m H M x)
    (hj : 4096 ≤ J) (hm : 16*J ≤ m) (ha : a.val * H ≤ 1) :
    let θ := stepRadius H J
    let R := A * ((a.val * θ)⁻¹)^(3/2:ℝ) * Singular.unit ν a ^ 2
    1 ≤ θ ∧ magnet ν θ ^ 2 ≤ R ∧ magnet ν (J*θ) ^ 2 ≤ R := by
  obtain ⟨ht,_,hu,_⟩ := p.witness hj (p.large_step hj hm).2 ha (le_refl (1:ℝ))
  have h₀ : 1 ≤ stepRadius H J := by omega
  have h₁ := Nat.le_mul_of_pos_left (stepRadius H J) (by omega : 0 < J)
  have ha' : a.val ≤ 1 := (le_mul_of_one_le_right a.property.le
    (Nat.one_le_cast.mpr (show 1 ≤ H from (by norm_num : 1 ≤ 8).trans p.wide))).trans ha
  exact ⟨h₀,g ha' h₀ le_rfl (h₁.trans hu),g ha' h₀ h₁ hu⟩

theorem Magnetic.word (g : Magnetic ν A) (hν : IsFreeBoundaryState betaChi ν)
    (hA : 0 < A) (hD : 0 < D) (hh : 0 < h) (hK : 1 ≤ K) (hQ : 0 < Q)
    (p : Layout m H M x) (hj : 4096 ≤ J) (hm : 16*J ≤ m) (ha : a.val * H ≤ 1)
    (hz : (a.val * stepRadius H J)⁻¹ ≤ Q) (l : Fin n → Fin 2) :
    allowance ν a J H D K (maskSize n h K) l x ≤
      wordFee n A D Q K h * Singular.word ν n a l x := by
  obtain ⟨ht,h₁,h₂⟩ := g.both p hj hm ha
  have hS := (NonGaussian.Mesh.input_of_free hν).positive n l x
  have hT := Singular.unit_pos hν a
  have hU := magnet_pos hν ht
  have hV := magnet_pos hν (Nat.mul_pos (by omega : 0 < J) ht)
  have ha' : 0 < a.val := a.property
  have hN := maskSize_one hh hK n
  have he := word_sum hD hA hQ hS hT.le hU.le hV.le (by positivity) hz h₁ h₂ n
  unfold allowance mass
  rw [mul_assoc (K * maskSize n h K)]
  exact (mul_le_mul_of_nonneg_left he
    (mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans hN))).trans_eq (by
      unfold wordFee Singular.word
      ring)

theorem Magnetic.pair (g : Magnetic ν A) (hν : IsFreeBoundaryState betaChi ν)
    {y : Fin 2 → Site} (hA : 0 < A) (hh : 0 < h) (hK : 1 ≤ K) (hQ : 1 ≤ Q)
    (hk : K^2 = 16 * Singular.growth a 2 y)
    (p : Layout m H M y) (hj : 4096 ≤ J) (hm : 16*J ≤ m) (ha : a.val * H ≤ 1)
    (hz : (a.val * stepRadius H J)⁻¹ ≤ Q * Singular.cost a y) (l : Fin 2 → Fin 2) :
    allowance ν a J H D K (maskSize 2 h K) l y ≤
      pairFee A D Q h * Singular.pair ν 2 a l y := by
  obtain ⟨ht,h₁,h₂⟩ := g.both p hj hm ha
  have hS := (NonGaussian.Mesh.input_of_free hν).positive 2 l y
  have hw : 1 ≤ Singular.cost a y := le_add_of_nonneg_right (by positivity)
  have ha' : 0 < a.val := a.property
  have hN := maskSize_one hh (le_refl (1:ℝ)) 2
  have he := pair_sum (D := D) hA hQ hS hw (by positivity) hz h₁ h₂
  unfold allowance mass
  rw [mul_assoc (K * maskSize 2 h K)]
  refine (mul_le_mul (mask_square hK 2) he (by positivity)
    (mul_nonneg (sq_nonneg K) (zero_le_one.trans hN))).trans_eq ?_
  rw [hk,pairFee,Singular.pair,Singular.profile]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
