module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Unit

/-! The zeroth magnetic word with one thermal label controls the first
absolute moment of the normalized first-axis prediction at its own
scale. The thermal lower power compares this unit with every fixed
positive fraction of the lattice length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Critical.Interaction
open Stress.Fixed (prediction prediction_smul)
open Thermal.Dose.Cumulant (Label mark)
open Thermal.Dose.Forest (gap height thermal)
open Thermal.Dose.Prediction (group group_one)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {s : Set ℝ} {r n k M : ℕ} {H ρ : ℝ}

theorem own_bound (h : Thermal.Dose.Prediction.Local ν (Unit.T ν) M n 12 k (11/4) H)
    (hn : 0 < n) (hk : k ≤ n) : prediction (normalized ν n) n ≤ H := by
  let x := fun _ : Label 1 => ((0,0) : LatticeBond)
  let i : Label 1 := .inl 0
  have hd (u) (_hu : u ∈ ({i} : Finset (Label 1))) (v) (_hv : v ∈ ({i} : Finset (Label 1))) :
      (k : ℝ) * gap (x u) (x v) ≤ n := by
    simpa [x,gap] using (Nat.cast_le (α := ℝ)).mpr hk
  obtain ⟨t,ht,hp⟩ := h x false 0 {i} (by simp) i (by simp) n hk hd
  have hi : i = t.root := (Finset.mem_singleton.mp ht.1).symm
  have he : Thermal.Dose.Prediction.observe (x i).1
      (group ν (Unit.T ν) M n 12 x false 0 {i}) = (-1 : ℝ) • normalized ν n := by
    funext σ
    have hh : Thermal.Dose.Cumulant.heat i := rfl
    have hz : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
      funext u
      simp [QFTInfra.Lattice.MaximalCorrelation.translate]
    have hv : (0,0) ∈ incidentBonds (box (M*n)) :=
      mem_incident.mpr (.inl (Critical.mem_box_norm.mpr (by rw [norm_zero]; positivity)))
    simp only [Thermal.Dose.Prediction.observe, group_one, ite_eq_left hh,
      x, neg_zero, hz, thermal, ite_eq_left hv,
      normalized, Pi.smul_apply, smul_eq_mul, Unit.T, Unit.U, ContinuousMap.sub_apply,
      ContinuousMap.const_apply]
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by positivity : (n : ℝ)^3 ≠ 0)]
    ring
  have hm : mark n (11/4) n = 1 := by
    simp [mark,height,div_self (by positivity : (n : ℝ) ≠ 0)]
  have ht' : t.product n (11/4) x {i} = 1 := by
    simp [Thermal.Dose.Cumulant.Tree.product,Thermal.Dose.Cumulant.Tree.link,hi]
  rw [he,prediction_smul,abs_neg,abs_one,one_mul,ht',hm,mul_one,mul_one] at hp
  exact hp

theorem ratio_bound (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p s) (he : ∀ e ∈ s, e < 11/4)
    (hρ : 0 < ρ) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Unit.p ν ⌊ρ * (n : ℝ)⌋₊ / Unit.p ν n ≤ C := by
  obtain ⟨d,c,hd,_,hc,hb⟩ := hs.lower_power hν hS hp he
  let A := c * (ρ/2)^d
  have hA : 0 < A := by unfold A; positivity
  refine ⟨max 1 A⁻¹,zero_lt_one.trans_le (le_max_left ..),?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_nat_floor_mul_atTop _ hρ).eventually
    (eventually_gt_atTop 0)] with n hn hr
  let r := ⌊ρ * (n : ℝ)⌋₊
  have hn' := Unit.p_pos hν n
  rcases le_total n r with h | h
  · exact ((div_le_one hn').mpr (Unit.p_antitone hν h)).trans (le_max_left ..)
  have hsmall : ρ/2 ≤ (r : ℝ) / n := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < n)]
    have h₁ : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
    have h₂ : ρ * n < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h₁,h₂]
  have hh : A * Unit.p ν r ≤ Unit.p ν n :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hsmall (zero_le_one.trans hd.le)) hc.le)
      (Unit.p_nonneg ν r)).trans (hb r n hr h)
  refine le_trans ?_ (le_max_right ..)
  rw [div_le_iff₀ hn', inv_mul_eq_div, le_div_iff₀' hA]
  exact hh

theorem scale_event {r n : ℕ} {C ε δ : ℝ} (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (h : Event r (normalized ν r) ε δ) (hC : Unit.p ν r / Unit.p ν n ≤ C) :
    Event r (normalized ν n) (C * ε) δ := by
  intro E he hsize
  have h₁ := Unit.p_pos hν r
  have h₂ := Unit.p_pos hν n
  have hu : normalized ν n = fun σ => Unit.p ν r / Unit.p ν n * normalized ν r σ := by
    funext σ
    unfold normalized
    rw [div_mul_eq_mul_div,mul_div_cancel₀ _ h₁.ne']
  rw [hu, integral_const_mul, abs_mul, abs_of_pos (div_pos h₁ h₂)]
  exact mul_le_mul hC (h _ he hsize) (abs_nonneg _) ((div_pos h₁ h₂).le.trans hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction
