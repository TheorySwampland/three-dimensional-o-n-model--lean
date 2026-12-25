module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Couple
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Result

/-! The deficits of the volume windows are summable over dyadic scales,
summable/window.md. The homogeneous limit of a divergent sum would satisfy the
laws of summable/average.md and summable/double.md, which force it to vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration N)}

/-- The energy input of summable/laplacian.md holds for every boundary state. -/
theorem input (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : Input β i j ν :=
  ⟨h,hij,Energy.summable_dyadic h i j⟩

/-- The elimination of homogeneous four window forms, in place of summable/star.md. -/
def Elimination : Prop :=
  ∀ S : Form, Homogeneous S → Outer S → Local S → ∀ f, Window f → (∀ x, 0 ≤ f x) → S f f f f = 0

theorem summable_of_elimination (he : Elimination) (I : Input β i j ν) :
    Summable (deficit i j ν) := by
  by_contra hs
  have hd := Divergent.of_not_summable (deficit_nonneg I.positive)
    (exists_deficit_bound I.state I.symmetric i j) hs
  obtain ⟨Λ,hΛ⟩ := exists_average hd
  have hS := averaged_homogeneous I.symmetric I.state.stationary I.positive hd hΛ
  have hl := lone I hd hΛ
  have h := he _ hS (Propagate.outer_of_near hS hl (near I hd hΛ)) (Propagate.local_of_lone hS hl)
    (unitCube 0) (unitCube_window 0) (unitCube_nonneg 0)
  rw [averaged_unitCube I.symmetric hΛ] at h
  exact one_ne_zero h

/-- The volume deficits are summable, summable/window.md. -/
theorem summable_deficit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Summable (deficit i j ν) :=
  summable_of_elimination (fun _ hS ho hl => Eliminate.vanish hS ho hl) (input h hij)

/-- All four window forms in boxes of radius `2 ^ (k + M)` are below one summable
sequence, summable/window.md (1). -/
theorem window_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (M k : ℕ)
    {f g p q : Site →₀ ℝ} (hf : ∀ x, |f x| ≤ cube (2^(k+M)) x)
    (hg : ∀ x, |g x| ≤ cube (2^(k+M)) x) (hp : ∀ x, |p x| ≤ cube (2^(k+M)) x)
    (hq : ∀ x, |q x| ≤ cube (2^(k+M)) x) :
    |form i j ν f g p q| / 1024^k ≤ 1024^M * deficit i j ν (k+M) := by
  have I := input h hij
  have h1 := form_le I.symmetric I.positive zero_le_one zero_le_one zero_le_one zero_le_one
    (fun x => (hf x).trans_eq (one_mul _).symm) (fun x => (hg x).trans_eq (one_mul _).symm)
    (fun x => (hp x).trans_eq (one_mul _).symm) (fun x => (hq x).trans_eq (one_mul _).symm)
  rw [div_le_iff₀ (by positivity)]
  have e : (1024:ℝ)^(k+M) = 1024^k * 1024^M := pow_add _ _ _
  refine h1.trans_eq ?_
  rw [deficit,e]
  field_simp

/-- The deficits `⟨X_f ^ 2⟩ ^ 2 - ⟨X_f ^ 4⟩ / 3` of one fixed window in infrared
units are summable. -/
theorem summable_window (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    {φ : Space → ℝ} (hφ : Window φ) :
    Summable fun k => (green i ν (sample k φ) (sample k φ) ^ 2 -
      (∫ σ, field i (sample k φ) σ ^ 4 ∂ν.toMeasure) / 3) / 1024^k := by
  have I := input h hij
  obtain ⟨n,C,hC,hb⟩ := hφ.le_cube
  have hm : Summable fun k => C*C*C*C*1024^n * deficit i j ν (k+n) :=
    ((summable_nat_add_iff n).mpr (summable_deficit h hij)).mul_left _
  refine .of_norm_bounded_eventually_nat hm (Filter.eventually_atTop.mpr ⟨n,fun k hk => ?_⟩)
  rw [← Cone.diagonal hij h,Real.norm_eq_abs]
  exact (scaled_le I.symmetric I.positive hk hC hC hC hC hb hb hb hb).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
