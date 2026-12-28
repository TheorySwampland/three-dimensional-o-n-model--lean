module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Dose
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-!
# Small lattice averages in the closed screening annulus

Moving a point a short distance towards radius fifteen gives a
uniform buffer even at either boundary. A translated lattice box
in that buffer realizes a positive fraction of the cell count.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Transport

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology InnerProductSpace
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m r : ℕ} {X : ℕ → Observable}


private theorem inward {x : Point 2} (hx : x ∈ region) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ y : Point 2, 12 + 3*δ ≤ ‖y‖ ∧ ‖y‖ ≤ 18 - 3*δ ∧ dist y x ≤ 3*δ := by
  obtain ⟨h₁,h₂⟩ := hx
  have hp : 0 < ‖x‖ := by linarith
  let t := (1-δ) + 15*δ / ‖x‖
  have ht : 0 ≤ t := add_nonneg (sub_nonneg.mpr hd') (by positivity)
  have he : t * ‖x‖ = (1-δ)*‖x‖ + 15*δ := by
    dsimp only [t]
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hd')
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hd')
  refine ⟨t • x, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, he, dist_eq_norm,
    show t • x - x = (t-1) • x by rw [sub_smul, one_smul],
    norm_smul, Real.norm_eq_abs, show |t - 1| * ‖x‖ = |(t-1) * ‖x‖| by rw [abs_mul, abs_of_pos hp], abs_le]
  constructor
  · linarith
  constructor
  · linarith
  rw [sub_mul, one_mul, he]
  constructor <;> nlinarith

private theorem shell_of_region {x : Site} (hr : 0 < r)
    (hx : position (mesh r) x ∈ region) : x ∈ shell r := by
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  change 12 ≤ ‖position (mesh r) x‖ ∧ ‖position (mesh r) x‖ ≤ 18 at hx
  rw [show ‖position (mesh r) x‖ = (mesh r).val * ‖x‖ from norm_sample_site _ _,
    mesh_val hr, ← div_eq_inv_mul, le_div_iff₀ hp, div_le_iff₀ hp] at hx
  refine Finset.mem_sdiff.mpr ⟨mem_box_norm.mpr ?_, fun h => ?_⟩
  · exact_mod_cast hx.2
  have he : (((12*r-1 : ℕ)) : ℝ) < 12 * (r : ℝ) := by
    exact_mod_cast (show 12*r-1 < 12*r by omega)
  exact (mem_box_norm.mp h).not_gt (he.trans_le hx.1)

private theorem average_sites {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hr : 0 < r) (hm : (mesh r).val ≤ δ) (x : Point 2) (hx : x ∈ region) :
    ∃ D : Finset Site, D ⊆ shell r ∧ (δ * (r:ℝ)) ^ 3 ≤ (D.card : ℝ) ∧
      ∀ y ∈ D, dist (position (mesh r) y) x ≤ 5*δ := by
  obtain ⟨y,h₁,h₂,h₃⟩ := inward hx hd hd'
  let i := Collision.cell (mesh r) y
  let A := box ⌊δ * r⌋₊
  let D := A.map (Equiv.addRight i).toEmbedding
  have hdD (u : Site) (hu : u ∈ D) : dist (position (mesh r) u) y ≤ 2*δ := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hu
    have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
    have hb : dist (position (mesh r) (v+i)) (position (mesh r) i) ≤ δ := by
      rw [site_distance, mesh_val hr, dist_eq_norm, add_sub_cancel_right, ← div_eq_inv_mul,
        div_le_iff₀ hp]
      exact (mem_box_norm.mp hv).trans (Nat.floor_le (by positivity))
    exact (dist_triangle _ (position (mesh r) i) _).trans
      ((add_le_add hb ((Collision.rounded_dist (mesh r) y).trans hm)).trans_eq (by ring))
  refine ⟨D, fun u hu => shell_of_region hr ?_, ?_, fun u hu => ?_⟩
  · have hk := hdD u hu
    rw [dist_eq_norm] at hk
    obtain ⟨hl,hu⟩ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hk)
    change 12 ≤ ‖position (mesh r) u‖ ∧ ‖position (mesh r) u‖ ≤ 18
    constructor <;> linarith
  · rw [show D.card = (2*⌊δ * r⌋₊+1)^3 by simp only [D, A, Finset.card_map, box_card]]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by
      linarith only [Nat.lt_floor_add_one (δ * (r:ℝ)), Nat.cast_nonneg (α := ℝ) ⌊δ * r⌋₊]) _
  exact (dist_triangle _ y _).trans ((add_le_add (hdD u hu) h₃).trans_eq (by ring))

theorem average_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ x ∈ region,
      ∃ D : Finset Site, D ⊆ shell r ∧ 0 < D.card ∧
        (z (mesh r)).val / (D.card : ℝ) ≤ C / Report.unit ν r ∧
        ∀ y ∈ D, dist (position (mesh r) y) x ≤ ε := by
  let δ := min 1 (ε/5)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨L,hL,hb⟩ := Pressure.box_upper hν hS h
  refine ⟨Real.sqrt L / δ ^ 3, by positivity, ?_⟩
  filter_upwards [hb, eventually_gt_atTop 0, mesh_vanishing.eventually_le_const hd]
    with r hB hr hm x hx
  obtain ⟨D,hD,hc,hxD⟩ := average_sites hd (min_le_left _ _) hr hm x hx
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hdc : 0 < (D.card : ℝ) := lt_of_lt_of_le (by positivity) hc
  refine ⟨D,hD, Nat.cast_pos.mp hdc, ?_, fun y hy => (hxD y hy).trans ?_⟩
  · rw [div_le_div_iff₀ hdc (Report.unit_pos hν hr)]
    calc
      _ ≤ Real.sqrt L * (r : ℝ)^3 := by
        have hsum := Threshold.boxSum_pos hν r
        apply le_of_sq_le_sq _ (by positivity)
        rw [Report.unit, mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hL.le]
        convert mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (r:ℝ)^3) using 1 <;> ring
      _ = Real.sqrt L / δ ^ 3 * (δ * (r:ℝ))^3 := by rw [mul_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  linarith only [show δ ≤ ε/5 from min_le_right _ _]

theorem average_box (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {x : Point 2} (hx : x ∈ region)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∃ D : Finset Site, D ⊆ shell r ∧ 0 < D.card ∧
      (z (mesh r)).val / (D.card : ℝ) ≤ C / Report.unit ν r ∧
      ∀ y ∈ D, dist (position (mesh r) y) x ≤ ε := by
  obtain ⟨C,hC,hc⟩ := average_uniform hν hS h he
  exact ⟨C,hC, hc.mono fun _ H => H x hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Transport
end
