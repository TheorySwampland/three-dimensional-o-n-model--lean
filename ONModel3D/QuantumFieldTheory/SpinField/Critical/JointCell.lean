module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeTransfer
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.GridDecay

/-! Uniform cell masses away from all coincidence diagonals. Take
one lattice delta in each slot of os/angular.md (2), with the mesh
amplitude included and a reciprocal cell volume as slot weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {i : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {r : ℝ}

theorem weightedSpin_point (S : Finset Site) {x : Site} (hx : x ∈ S)
    (c : ℝ) (σ : SpinConfiguration N) (i : Fin N) :
    weightedSpin S (fun y => if y = x then c else 0) σ i = c * (σ x).val i := by
  simp only [weightedSpin_apply,ite_mul,zero_mul,Finset.sum_ite_eq',ite_eq_left hx]

theorem LatticeSourceEstimate.point (h : LatticeSourceEstimate ν i)
    (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (b : Spacing) (l : Fin n → Fin N) (z : Fin n → Site) (d : Fin n → ℝ)
    (hd : ∀ a, 0 < d a) :
    |jointWeight ν b l z| ≤ Real.exp (offDiagonal d (fun j k =>
      amplitude ν (meshRadius b)^2 * spinTwoPoint ν (z k - z j) / (N:ℝ))) / ∏ j, d j := by
  let S := Finset.univ.image z
  let A := amplitude ν (meshRadius b)
  let c (j : Fin n) (y : Site) := if y = z j then A else 0
  have hc (j : Fin n) (y) (_ : y ∈ S) : |c j y| ≤ c j y := by
    refine (abs_of_nonneg ?_).le
    unfold c
    split
    · exact (amplitude_pos hg (meshRadius_pos b)).le
    · exact le_rfl
  have he (j : Fin n) (σ : SpinConfiguration N) (k : Fin N) :
      weightedSpin S (c j) σ k = A * (σ (z j)).val k :=
    weightedSpin_point S (Finset.mem_image_of_mem _ (Finset.mem_univ j)) A σ k
  have hpair (j k) :
      (∫ σ, weightedSpin S (c j) σ i * weightedSpin S (c k) σ i ∂ν.toMeasure) =
        A^2 * spinTwoPoint ν (z k - z j) / (N:ℝ) := by
    simp only [he,mul_mul_mul_comm A _ A,integral_const_mul,hs.coordinate_pair ht]
    ring
  have hb := h _ S l c c d hc hd
  have hm : (∫ σ, ∏ j, weightedSpin S (c j) σ (l j) ∂ν.toMeasure) = jointWeight ν b l z := by
    simp only [he,Finset.prod_mul_distrib,Fin.prod_const,integral_const_mul,jointWeight,
      spinMoment,A]
  simp only [hm,hpair] at hb
  exact hb

def cellConstant (n : ℕ) (r : ℝ) : ℝ :=
  Real.exp ((n:ℝ) * (((n-1:ℕ):ℝ) * (gridDecayConstant * (r⁻¹ ^ 3 + r⁻¹))))

theorem cellConstant_pos (n : ℕ) (r : ℝ) : 0 < cellConstant n r := Real.exp_pos _

theorem LatticeSourceEstimate.cell_bound (h : LatticeSourceEstimate ν i)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (b : Spacing) (l : Fin n → Fin N)
    (z : Fin n → Site) (hr' : 0 < r)
    (hz : ∀ j k, j ≠ k → r ≤ dist (jointPoint b z j) (jointPoint b z k)) :
    |jointWeight ν b l z| ≤ cellConstant n r * b.val^(3*n) := by
  let K (j k : Fin n) :=
    amplitude ν (meshRadius b)^2 * spinTwoPoint ν (z k - z j) / (N:ℝ)
  let d : Fin n → ℝ := fun _ => (b.val^3)⁻¹
  have hb : 0 < b.val := b.property
  have hp (j k) (hjk : j ≠ k) :
      d j * d k * K j k ≤ gridDecayConstant * (r⁻¹ ^ 3 + r⁻¹) := by
    have hle := grid_spinTwoPoint hr hs hg b (z j) (z k) hr' (hz j k hjk)
    have hk : K j k ≤ gridDecayConstant * (r⁻¹ ^ 3 + r⁻¹) * b.val^6 :=
      (div_le_self (mul_nonneg (sq_nonneg _) (hg _))
        (show 1 ≤ (N:ℝ) by exact_mod_cast N.pos)).trans hle
    refine (mul_le_mul_of_nonneg_left hk (by unfold d; positivity :
      0 ≤ d j * d k)).trans_eq ?_
    unfold d
    field_simp
  have hu := offDiagonal_one (K := fun j k => d j * d k * K j k) hp
  simp only [offDiagonal,one_mul,Fintype.card_fin] at hu
  have ht := h.point hs hr.stationary hg b l z d (fun _ => by unfold d; positivity)
  have he : (∏ j, d j) = (b.val^(3*n))⁻¹ := by
    unfold d
    rw [Fin.prod_const,inv_pow,pow_mul]
  rw [he,div_inv_eq_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
