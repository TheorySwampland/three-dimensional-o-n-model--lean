module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Simulation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Enlarge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Result

/-! The depth of the reported table can be chosen after the reverse
moment exponent. Any extra finite power of the depth required by the
response calculation fits the same choice of aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Filter NonGaussian Displacement

namespace Nets

variable {ν : Grid.Law} {α a D q d : ℝ} {k : ℕ}

theorem choose_depth {γ : ℝ} (hg : 0 < γ) (hα : 0 < α) (hα' : α ≤ 1) (C : ℝ) :
    ∃ A κ : ℝ, 1 < A ∧ 1 < A * γ ∧ Parameters α κ ∧
      κ * A * 3 < 1 ∧ κ * A * C < 1 := by
  let A := 1 + γ⁻¹
  have ha : 1 < A := lt_add_of_pos_right _ (inv_pos.mpr hg)
  have hg' : 1 < A * γ := by
    rw [show A = 1 + γ⁻¹ from rfl,add_mul,one_mul,inv_mul_cancel₀ hg.ne']
    linarith
  let P := A * (4 + |C|)
  have hp : A * 3 < P := by
    unfold P
    exact mul_lt_mul_of_pos_left (by linarith [abs_nonneg C]) (by linarith)
  have hp' : 1 < P := by linarith
  have hpos := zero_lt_one.trans hp'
  refine ⟨A,1/P,ha,hg',⟨hα,hα',by positivity,(div_lt_one hpos).mpr hp'⟩,?_,?_⟩
  · rwa [div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div,div_lt_one hpos]
  · rw [div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div,div_lt_one hpos]
    exact mul_lt_mul_of_pos_left (by linarith [le_abs_self C]) (by linarith)

theorem gaussian_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hk : 4 ≤ (k : ℝ)) (ha : 0 < a) (hD : 1 ≤ D) (hq : 0 ≤ q)
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hplane : Planes ν α)
    (hsec : SectorBound ν (Grid.Window.standard k hk) k d a D q) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ A κ : ℝ, 1 < A → 1 < A * γ →
      Parameters α κ → κ * A * 3 < 1 → ∃ c H p : ℝ, 0 < c ∧ 0 < H ∧ 0 ≤ p ∧
        RootBound ν (Grid.gaussian ν k hk d) (reportScale α κ) A 2040 γ c H p := by
  obtain ⟨γ,c,hγ,hγ',hc',hb⟩ := rootBound hν ht
  refine ⟨γ,hγ,hγ',?_⟩
  intro A κ hA _ hp hsize
  let W := Grid.Window.standard k hk
  have ha' := zero_lt_one.trans hA
  have he := estimates_of_sector (K := 2040) W (Grid.Window.standard_even k hk) hν
    hp hk ha' hsize ha hD hq hc hplane hsec
  have hχ := jointCoefficient_pos W k (by positivity : 0 ≤ 2 * D)
  have hh := hb hp hk d ha' le_rfl (half_pos (half_pos ha)) hχ.le he
  exact ⟨_,_,_,Heat.rate_pos hc' (half_pos (half_pos ha)),price_pos hk W _,
    le_trans (by norm_num : (0:ℝ) ≤ 27) (le_max_left _ _),hh⟩

/-- Both cubic types use one and the same table protocol. -/
theorem gaussian_realization {a₀ a₁ C₀ C₁ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hd : Shell.Detects ν) (ho : OddGain ν a₀ C₀) (he : EvenGain ν a₁ C₁)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (h₀ : 0 < C₀) (h₁ : 0 < C₁)
    (hk : 4 ≤ (k : ℝ)) (ha : 0 < a) (hD : 1 ≤ D) (hq : 0 ≤ q)
    (hα : 0 < α) (hα' : α ≤ 1)
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hplane : Planes ν α)
    (hsec : SectorBound ν (Grid.Window.standard k hk) k d a D q) (C : ℝ) :
    ∃ A κ : ℝ, 1 < A ∧ Parameters α κ ∧ κ * A * 3 < 1 ∧ κ * A * C < 1 ∧
      let Q := physical (Grid.gaussian ν k hk d) (reportScale α κ) A
      (∀ P, TrueResponse P (Response.projection Q P)) ∧
      CellMoment ν (reportScale α κ) Q ∧
      ∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0 := by
  obtain ⟨γ,hγ,_,hb⟩ := gaussian_bound hν ht hk ha hD hq hc hplane hsec
  obtain ⟨A,κ,hA,hAγ,hp,hκ,hC⟩ := choose_depth hγ hα hα' C
  obtain ⟨c,H,p,hc',hH,hu,hr⟩ := hb A κ hA hAγ hp hκ
  have hA' := zero_le_one.trans hA.le
  have hl := Grid.gaussian_localBound_of_le hν hk d hp hA' (by norm_num : (102:ℝ) ≤ 2040)
  exact ⟨A,κ,hA,hp,hκ,hC,hr.realization hl hp hA' (by norm_num) hAγ hc' hH hu
    (Grid.Net.bound_pos _ hk) (by norm_num) ho he ha₀ ha₁ h₀ h₁ hν ht hd⟩

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
