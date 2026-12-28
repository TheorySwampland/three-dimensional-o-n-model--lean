module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Radius

/-! Summation of the local quadratic and remainder readings while holding
the report spacing fixed. The constants are uniform as the spacing
subsequently tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Displacement


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {U : Network} {A : ℝ}

variable {u : Test} {R : Local.Region u} {d ε : ℝ} {k : ℕ}
    {Y : ℝ → ℕ → Site → Observable} {P : ℕ → Observable → ℝ → Prop}

def Initial (R : Local.Region u) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (A : ℝ) (k : ℕ) (P : ℕ → Observable → ℝ → Prop)
    (Y : ℝ → ℕ → Site → Observable) : Prop :=
  ∃ C K q : ℝ, 0 < C ∧ 0 < K ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ R.roots (mesh n),
      let r := reportRadius (fun _ => h) C A n
      let B := Local.cost k A K q h
      Local.Reading ν r (Y h n x) B ∧ P r (Y h n x) B

theorem Initial.error (hi : Initial R ν A k P Y) (hg : Local.WallGain ν d P)
    (hd : 0 < d) (he : d + k = 3 + ε) (hε : 0 < ε)
    (hν : IsFreeBoundaryState betaChi ν) (hw : WallComparison ν) (hp : SpinPrediction z) :
    Error (fun h n => R.total ν z n h (Y h n)) := by
  obtain ⟨C, K, q, hC, hK, hi⟩ := hi
  obtain ⟨ρ, hρ, U, hU, hu⟩ := R.comparison_uniform hν hw hp
  obtain ⟨m, hm, V, hV, hv⟩ := hg
  let D := 4*C/ρ
  have hD : 0 < D := by unfold D; positivity
  have hδ := R.margin.pos
  refine ⟨U * (V * D ^ d * K), ε/2, by positivity, half_pos hε, ?_⟩
  filter_upwards [hi, positive, small, depth_pos A, radius_bound hC hρ A m,
    absorb hε A (q + (3 + ε)), tendsto_spacing.eventually_le_const
      (show 0 < R.margin.radius / 14 by positivity)] with h hh hh' h₁ hM hr hb hmargin
  have hW : 0 < Local.width A h := mul_pos hh' hM
  have hB : 0 ≤ Local.cost k A K q h := by unfold Local.cost; positivity
  filter_upwards [hh, hu, hr, (radius_tends hC hh' hM).eventually hv,
    mesh_vanishing.eventually_le_const (half_pos hδ)] with n hn hu' hratio hv' hmesh
  have hs : (mesh n).val + 7 * |h| ≤ R.margin.radius := by rw [abs_of_pos hh']; linarith
  let G := V * (D * Local.width A h) ^ d * Local.cost k A K q h
  refine le_trans (hu' h (by rwa [abs_of_pos hh']) hs (Y h n) G
    (by unfold G; positivity) ?_) ?_
  · intro x hx
    obtain ⟨hX, hP⟩ := hn x hx
    have hle := (Nat.le_mul_of_pos_left _ hm).trans hratio.1
    refine ⟨hX.box.measurable, hX.box.memLp.integrable (by norm_num),
      dependsOn_box_mono hle hX.box.dependsOn, ?_⟩
    exact (hv' _ _ hB hX hP _ hratio.1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hratio.2 hd.le) hV.le) hB)
  · unfold G
    rw [Local.gain_cost hh' hM hD V K q he, mul_assoc U]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) hU.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse
end
