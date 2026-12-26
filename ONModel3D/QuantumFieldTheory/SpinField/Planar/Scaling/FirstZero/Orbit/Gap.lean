module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Defect
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Strict.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Strict.Coefficient

/-! Strictness at a nearby pair of centers. Localization retains a
positive fraction of the initial defect inside two prescribed disjoint
balls. Only the reading at their limiting pair is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter Metric NonGaussian QFTInfra.Foundation
open Return (Tail)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt isUnitBumpAt_unitBumpTest)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge} {Δ : ℝ} {U : Tail}
    {x y : Point 2} {f g : RealTest} {r ε : ℝ}

private theorem shrink (h : Snapshot ν S z μ U) (hf : IsUnitBumpAt f x r) (hg : Window g)
    (hd : 0 < defect μ f f g g) (he : 0 < ε) :
    ∃ (a : Point 2) (p : RealTest), a ∈ closedBall x r ∧ IsUnitBumpAt p a ε ∧
      defect μ f f g g / 4 < defect μ p p g g := by
  let L : RealTest →ₗ[ℝ] ℝ :=
    { toFun := fun p => defect μ p f g g
      map_add' := fun a b => defect_add_left h.regular.products a b f g g
      map_smul' := fun a b => defect_smul_left μ a b f g g }
  obtain ⟨a,p,ha,hp,hl⟩ := Defect.select_patch hf L (half_lt_self hd) he
  refine ⟨a,p,ha,hp,lt_of_mul_lt_mul_right ?_ hd.le⟩
  have hs := (pow_lt_pow_left₀ hl (half_pos hd).le (by decide : (2 : ℕ) ≠ 0)).trans_le
    (h.defect_sq_le hp.hasCompactSupport hf.hasCompactSupport hg hg)
  change (defect μ f f g g / 2) ^ 2 < _ at hs
  exact lt_of_eq_of_lt (by ring) hs

private theorem shrink_pair (h : Snapshot ν S z μ U) (hf : IsUnitBumpAt f x r)
    (hg : IsUnitBumpAt g y r) (hd : 0 < defect μ f f g g) (he : 0 < ε) :
    ∃ (a b : Point 2) (p q : RealTest), a ∈ closedBall x r ∧ b ∈ closedBall y r ∧
      IsUnitBumpAt p a ε ∧ IsUnitBumpAt q b ε ∧ defect μ f f g g / 16 ≤ defect μ p p q q := by
  obtain ⟨a,p,ha,hp,hl⟩ := shrink h hf ⟨hg.hasCompactSupport,hg.nonneg⟩ hd he
  have hpos := (div_pos hd (by norm_num : (0 : ℝ) < 4)).trans hl
  rw [defect_swap] at hpos
  obtain ⟨b,q,hb,hq,hr⟩ := shrink h hg ⟨hp.hasCompactSupport,hp.nonneg⟩ hpos he
  refine ⟨a,b,p,q,ha,hb,hp,hq,?_⟩
  rw [defect_swap μ g g, defect_swap μ q q] at hr
  linarith only [hl,hr]

private theorem gap_limit (h : SampleAt ν S z μ Γ U) (hxy : x ≠ y)
    {p q : ℕ → RealTest} (hp : Concentrates p x) (hq : Concentrates q y) :
    Tendsto (fun n => defect μ (p n) (p n) (q n) (q n)) atTop
      (𝓝 (2 * Γ.kernel x y ^ 2 - reading μ 2 x y)) := by
  have ht : Tendsto (fun n => (moment μ [p n] [q n]).re) atTop (𝓝 (Γ.kernel x y)) := by
    rw [h.pair hxy]
    exact h.toSnapshot.repeat_reading 1 hxy p q hp hq
  rw [two_mul, sq]
  exact ((ht.mul ht).add (ht.mul ht)).sub (h.toSnapshot.repeat_reading 2 hxy p q hp hq)

/-- Every neighborhood of a separated pair contains a pair at which
the charge-two reading is strictly below the sum of the two pairings. -/
theorem SampleAt.near_gap (h : SampleAt ν S z μ Γ U)
    (hk : ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
      fourthCumulant μ e f < 0)
    {x y : Point 2} (hxy : x ≠ y) {ε : ℝ} (he : 0 < ε) :
    ∃ a b : Point 2, dist a x < ε ∧ dist b y < ε ∧ a ≠ b ∧
      reading μ 2 a b < 2 * Γ.kernel a b ^ 2 := by
  let R := min (ε / 2) (dist x y / 4)
  have hd := dist_pos.mpr hxy
  have hR : 0 < R := lt_min (half_pos he) (div_pos hd (by norm_num))
  have hsmall : R < ε := (min_le_left _ _).trans_lt (half_lt_self he)
  have hf := isUnitBumpAt_unitBumpTest x R hR
  have hg := isUnitBumpAt_unitBumpTest y R hR
  have hs := h.toSnapshot.defect_double_strict hk ⟨hf.hasCompactSupport,hf.nonneg⟩ (bump_ne hf)
    ⟨hg.hasCompactSupport,hg.nonneg⟩ (bump_ne hg)
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u v p q hu hv hp hq hl using fun n : ℕ =>
    shrink_pair h.toSnapshot hf hg hs (show 0 < r n by unfold r; positivity)
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,k,hk',ht⟩ :=
    ((isCompact_closedBall x R).prod (isCompact_closedBall y R)).tendsto_subseq
      (x := fun n => (u n,v n)) (fun n => ⟨hu n,hv n⟩)
  have hax := mem_closedBall.mp ha
  have hby := mem_closedBall.mp hb
  have hab : a ≠ b := by
    rintro rfl
    have hn := (dist_triangle_left x y a).trans (add_le_add hax hby)
    have hsep : R ≤ dist x y / 4 := min_le_right _ _
    linarith only [hd,hn,hsep]
  refine ⟨a,b,hax.trans_lt hsmall,hby.trans_lt hsmall,hab,sub_pos.mp ?_⟩
  have hleft : Concentrates (p ∘ k) a :=
    moving_bumps (hr.comp hk'.tendsto_atTop) ht.fst_nhds (fun n => hp (k n))
  have hright : Concentrates (q ∘ k) b :=
    moving_bumps (hr.comp hk'.tendsto_atTop) ht.snd_nhds (fun n => hq (k n))
  exact (div_pos hs (by norm_num : (0 : ℝ) < 16)).trans_le
    (ge_of_tendsto' (gap_limit h hab hleft hright) (fun n => hl (k n)))

theorem Sample.near_gap (h : Sample ν S z μ Δ U)
    (hk : ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
      fourthCumulant μ e f < 0)
    {x y : Point 2} (hxy : x ≠ y) {ε : ℝ} (he : 0 < ε) :
    ∃ a b : Point 2, dist a x < ε ∧ dist b y < ε ∧ a ≠ b ∧
      reading μ 2 a b < 2 * powerKernel Δ a b ^ 2 :=
  h.general.near_gap hk hxy he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
