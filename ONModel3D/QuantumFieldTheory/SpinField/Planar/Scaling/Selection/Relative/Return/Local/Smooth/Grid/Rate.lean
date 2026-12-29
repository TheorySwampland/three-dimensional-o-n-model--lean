module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Limit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! At a shared grid site the value error is the geometric tail of
the successive refinement errors at that identical physical point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid

open Filter Finset Set
open scoped Topology

variable {I E : Type}

theorem point_dilate_add {b : ℕ} (hb : 0 < b) (k j : ℕ) (z : I → ℤ) :
    point b (k+j) ((b^j) • z) = point b k z := by
  induction j with
  | zero => simp only [add_zero,pow_zero,one_nsmul]
  | succ j ih =>
    rw [Nat.add_succ,pow_succ',mul_smul,point_dilate hb,ih]

variable [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [Fintype I] [CompleteSpace E] in
theorem sample_grid {b : ℕ} (hb : 0 < b) (F : ℕ → (I → ℤ) → E) (k : ℕ) (z : I → ℤ) :
    sample b F [] k (point b k z) = F k z := by
  rw [sample,snap_point hb]
  simp only [normalized,strideDiff,List.length_nil,pow_zero,one_smul]

theorem limit_grid_error {b : ℕ} (hb : 1 < b) {U : Set (I → ℝ)} (hU : IsOpen U)
    {F : ℕ → (I → ℤ) → E} (hF : Estimates b U F) {K : Set (I → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) {P : ℕ} (hP : 0 < P) :
    ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop, ∀ z, point b k z ∈ K →
      ‖limit b F [] (point b k z)-F k z‖ ≤ C*(mesh b k)^P := by
  obtain ⟨A,hA,h⟩ := (hF K hK hKU).2 P
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp h
  let ρ := ((b:ℝ)⁻¹)^P
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hρ : 0 ≤ ρ := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hb'.le)) _
  have hρ' : ρ < 1 := pow_lt_one₀ (inv_nonneg.mpr (zero_le_one.trans hb'.le))
    (inv_lt_one_of_one_lt₀ hb') hP.ne'
  let C := A*(1-ρ)⁻¹
  have hC : 0 ≤ C := mul_nonneg hA (inv_nonneg.mpr (sub_nonneg.mpr hρ'.le))
  refine ⟨C,hC,eventually_atTop.mpr ⟨k₀,?_⟩⟩
  intro k hk z hz
  let y := point b k z
  let g (j : ℕ) := sample b F [] (k+j) y
  have hg (j : ℕ) : g j = F (k+j) ((b^j) • z) := by
    dsimp only [g,y]
    rw [← point_dilate_add hb₀ k j z,sample_grid hb₀]
  have he (j : ℕ) : dist (g j) (g (j+1)) ≤ A*(mesh b k)^P*ρ^j := by
    rw [hg,hg,dist_comm,dist_eq_norm,Nat.add_succ,pow_succ',mul_smul]
    refine (hk₀ (k+j) (hk.trans (Nat.le_add_right _ _)) _ (by rwa [point_dilate_add hb₀])).trans_eq ?_
    have hmesh : (mesh b (k+j))^P = (mesh b k)^P*ρ^j := by
      dsimp only [mesh,ρ]
      rw [pow_add,mul_inv,mul_pow,← inv_pow (b:ℝ) j,← pow_mul,← pow_mul,Nat.mul_comm j P]
    rw [hmesh,mul_assoc]
  have hgeom := summable_geometric_of_lt_one hρ hρ'
  have hbound (j : ℕ) : dist (g 0) (g j) ≤ A*(mesh b k)^P*(1-ρ)⁻¹ := by
    refine (dist_le_range_sum_dist g j).trans ((sum_le_sum fun i _ => he i).trans ?_)
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (pow_nonneg (mesh_pos hb₀ k).le _))
    exact (hgeom.sum_le_tsum (range j) (fun i _ => pow_nonneg hρ _)).trans_eq
      (tsum_geometric_of_lt_one hρ hρ')
  have ht : Tendsto g atTop (𝓝 (limit b F [] y)) := by
    have ht' := (sample_tendsto hb hU hF [] (hKU hz)).comp (tendsto_add_atTop_nat k)
    change Tendsto (fun j => sample b F [] (j+k) y) atTop (𝓝 (limit b F [] y)) at ht'
    simpa only [g,Nat.add_comm] using ht'
  have hlast := le_of_tendsto' (tendsto_const_nhds.dist ht) hbound
  rw [hg 0,add_zero,pow_zero,one_nsmul,dist_comm,dist_eq_norm] at hlast
  exact hlast.trans_eq (by dsimp only [C]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid
end
