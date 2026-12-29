module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Visit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Sample (outer Response Exterior)
open scoped Topology Ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R C K : ℝ} {a : ℕ → Spacing}
    {κ : Type} [Fintype κ] [FiniteDimensional ℝ (low Q Δ 21)]
    (e : OrthonormalBasis κ ℝ (low Q Δ 21))

abbrev Interior (R : ℝ) := Label (R/32) (R/16)

/-- Fixed axial lattice templates at a common physical radius, with the
scale selected before the exterior row. -/
theorem select (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : Letter.Packet.Field.Radial.System Q Δ)
    (ha : Vanishing a) (hr : Tendsto (fun i => (a i).val * (i:ℝ)) atTop (𝓝 R))
    (hR : 0 < R) (hR' : R < 1) (hK : 0 < K) (hC : 0 ≤ C)
    (hF : ∀ c : κ → Interior R →₀ ℝ, ∃ A ≥ (0:ℝ),
      ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
        Tendsto (fun n => law ν S (probeUnit ν S p) (a (r n))) atTop (𝓝 Q) →
        ∀ᶠ n in atTop, ∑ j, prediction (Sample.inner hν (a (r n)) (r n) (c j)).val (r n) ≤ A)
    (hw : ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
      Tendsto (fun n => law ν S (probeUnit ν S p) (a (r n))) atTop (𝓝 Q) →
      Response hν Q Δ (a ∘ r) r K C) :
    ∃ (c : κ → Interior R →₀ ℝ) (A : ℝ), 0 ≤ A ∧
      (low Q Δ 21).orthogonalProjectionOnto.comp (realize e c Q Δ) = 1 ∧
      ∀ᶠ B : ℕ in atTop, ∃ d : κ → Exterior →₀ ℝ,
        let f := realize e c Q Δ
        let g := (realize e d Q Δ).adjoint
        ‖g.comp f - 1‖ ≤ 1/4 ∧ IsUnit (g.comp f) ∧ ‖(g.comp f)⁻¹ʳ‖ ≤ 2 ∧
        (∀ n : ℕ, ‖Renew.marked (step Q Δ (B:ℝ)⁻¹)
          (Renew.remainder f g (g.comp f)⁻¹ʳ) n‖ ≤ (((B:ℝ)⁻¹)^20)^n) ∧
        ∃ U ∈ 𝓝 Q, ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (a i) ∈ U →
          Wall.Effective e ν A C B i (fun j => Sample.inner hν (a i) i (c j))
            (fun j => outer hν (a i) Δ (d j)) := by
  have hb : R/16 < R := by linarith only [hR]
  obtain ⟨c,hc,_,hd⟩ := prepare (a := R/32) (b := R/16) (a' := 1/4) (b' := 1/2)
    e hν hS hp hQ s (by positivity) (by linarith only [hR]) (hb.trans hR')
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨A,hA,hf⟩ := hF c
  let F (i : ℕ) (j : κ) := Sample.inner hν (a i) i (c j)
  have he := Wall.visit e s hν hS hp ha hK hC hA F hf
  refine ⟨c,A,hA,hc,?_⟩
  filter_upwards [he,eventually_ge_atTop 18] with B hB hB'
  have h₁ : (18:ℝ) ≤ B := by exact_mod_cast hB'
  have h₂ : 0 < (B:ℝ) := lt_of_lt_of_le (by norm_num) h₁
  let δ := min ((B:ℝ)⁻¹ ^ 21) (1/8)
  obtain ⟨d,hg,hn,hm,hu,hi,hchain⟩ := hd δ (by unfold δ; positivity) (min_le_right ..)
  have ht : (B:ℝ)⁻¹ ≤ 1/18 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h₁
  refine ⟨d,hm,hu,hi,hchain _ (inv_pos.mpr h₂) ht (min_le_left ..),?_⟩
  let G (i : ℕ) (j : κ) := outer hν (a i) Δ (d j)
  let g := (realize e d Q Δ).adjoint
  refine hB G g (g.comp (realize e c Q Δ)) hm hn ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (hg.trans (min_le_left _ _)) (pow_nonneg h₂.le 21)).trans_eq ?_
    rw [inv_pow,mul_inv_cancel₀ (pow_pos h₂ 21).ne']
  intro r ht' hl
  have hv : Vanishing (a ∘ r) := ha.comp ht'
  refine ⟨Sample.channel_limit hν hS hp hv hl s (hr.comp ht') hb e c d,?_⟩
  exact Sample.relay hν (a := a ∘ r) (r := r) e d
    (fun k hk => hw (r ∘ k) (ht'.comp hk) (hl.comp hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate
end
