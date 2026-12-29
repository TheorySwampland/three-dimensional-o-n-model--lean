module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Join
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Limit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! The thermal pairing envelope bounds the second moment of a partial
magnetic word uniformly along the microscopic realization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Stress.Multiple.Expansion.Window (Block)
open Integral (tensor tests tensor_integrable)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Topology

theorem part_square (b : Length.Band) {a : Spacing} (ha : a.val ≤ 1)
    (z : Spacing) (A : Block) (D : Set (Config 2 A.n)) :
    (∫ σ, (part a z A D σ)^2 ∂(XY.freeState b).toMeasure) =
      (2 : ℝ)^A.n * ∫ p in D ×ˢ D,
        Integral.sample b a z (Fin.append A.l A.l) (Fin.append p.1 p.2) *
          tests a (Fin.append A.f A.f) (Fin.append p.1 p.2) := by
  let ν := (XY.freeState b).toMeasure
  let v : Measure (Config 2 A.n) := volume
  let ρ := (v.restrict D).prod (v.restrict D)
  let l := Fin.append A.l A.l
  let f := Fin.append A.f A.f
  let g (p : Config 2 A.n × Config 2 A.n) := Fin.append p.1 p.2
  let J (σ : SpinConfiguration 2) (p : Config 2 A.n × Config 2 A.n) := tensor a l f σ (g p)
  have hs (σ) (p : Config 2 A.n × Config 2 A.n) :
      J σ p = tensor a A.l A.f σ p.1 * tensor a A.l A.f σ p.2 := by
    simp only [J,g,l,f,tensor,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  have hv : (volume : Measure (Config 2 A.n × Config 2 A.n)) = v.prod v :=
    Measure.volume_eq_prod _ _
  have hg : MeasurePreserving g (v.prod v) volume := by
    rw [← hv]
    exact Stress.Shear.Net.Window.append_volume
  have hi : Integrable (Function.uncurry J) (ν.prod (v.prod v)) :=
    ((MeasurePreserving.id ν).prod hg).integrable_comp_of_integrable
      (tensor_integrable (XY.freeState b) ha l f)
  have hi' : Integrable (Function.uncurry J) (ν.prod ρ) :=
    hi.mono_measure (Measure.prod_mono le_rfl
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))
  have hinner (σ) : (∫ x in D, tensor a A.l A.f σ x)^2 = ∫ p, J σ p ∂ρ := by
    simp_rw [hs]
    rw [integral_prod_mul,sq]
  have hscalar : ((Real.sqrt 2*z.val)^A.n)^2 = (2:ℝ)^A.n * z.val^(A.n+A.n) := by
    have h₂ : ((Real.sqrt 2)^A.n)^2 = (2:ℝ)^A.n := by
      rw [← pow_mul,Nat.mul_comm A.n 2,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hz : (z.val^A.n)^2 = z.val^(A.n+A.n) := by
      rw [← pow_mul,Nat.mul_two]
    rw [mul_pow,mul_pow,h₂,hz]
  calc
    _ = (2:ℝ)^A.n * z.val^(A.n+A.n) * (∫ σ, ∫ p, J σ p ∂ρ ∂ν) := by
      have he (σ) : (part a z A D σ)^2 =
          (2:ℝ)^A.n * z.val^(A.n+A.n) * ∫ p, J σ p ∂ρ := by
        rw [part,mul_pow,hscalar,hinner]
      simp only [he,integral_const_mul]
      rfl
    _ = (2:ℝ)^A.n * z.val^(A.n+A.n) * (∫ p, ∫ σ, J σ p ∂ν ∂ρ) :=
      congrArg _ (integral_integral_swap hi')
    _ = _ := by
      have hρ : ρ = volume.restrict (D ×ˢ D) := by
        dsimp only [ρ]
        rw [Measure.prod_restrict,← hv]
      rw [mul_assoc,← integral_const_mul,hρ]
      exact congrArg _ (integral_congr_ae (ae_of_all _ fun p => Integral.expectation b a z l f (g p)))

theorem part_vanish {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}
    {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    (h : Realization S b a z Q) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (A : Block) (hAc : A.compact)
    (D : ℕ → Set (Config 2 A.n)) (hD : ∀ m, MeasurableSet (D m))
    (hGone : ∀ᵐ x ∂volume, ∀ᶠ m in atTop, x ∉ D m) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, ∀ᶠ k in atTop,
      (∫ σ, (part (a k) (z k) A (D m) σ)^2 ∂(XY.freeState (b k)).toMeasure) ≤ ε := by
  let f := Fin.append A.f A.f
  let l := Fin.append A.l A.l
  have hf (i) : HasCompactSupport ⇑(f i) := by
    cases i using Fin.addCases with
    | left j => simpa only [f,Fin.append_left] using hAc j
    | right j => simpa only [f,Fin.append_right] using hAc j
  obtain ⟨H,hH,hDom⟩ := Integral.dominated (f := f) h hS hg hη hc hC hf
  let Pair := Config 2 A.n × Config 2 A.n
  let g (p : Pair) := Fin.append p.1 p.2
  have hgp : MeasurePreserving g volume volume := Stress.Shear.Net.Window.append_volume
  have hI : Integrable (fun p => |H (g p)|) volume := hgp.integrable_comp_of_integrable hH.abs
  let G (m : ℕ) := (D m ×ˢ D m).indicator (fun p => |H (g p)|)
  have hI' (m : ℕ) : Integrable (G m) volume := hI.indicator ((hD m).prod (hD m))
  have hzero : ∀ᵐ p : Pair, ∀ᶠ m in atTop, p.1 ∉ D m := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae hGone
  have ht' : Tendsto (fun m => ∫ p, G m p) atTop (𝓝 (∫ _ : Pair, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => |H (g p)|)
      (Eventually.of_forall fun m => (hI' m).aestronglyMeasurable)
      (Eventually.of_forall fun m => ae_of_all _ fun p => ?_) hI ?_
    · by_cases hp : p ∈ D m ×ˢ D m
      · simp only [G,Set.indicator_of_mem hp,Real.norm_eq_abs,abs_abs,le_refl]
      · simp only [G,Set.indicator_of_notMem hp,norm_zero,abs_nonneg]
    · filter_upwards [hzero] with p hp
      refine tendsto_const_nhds.congr' (hp.mono fun m hm => ?_)
      have hp' : p ∉ D m ×ˢ D m := fun hmem => hm hmem.1
      exact (Set.indicator_of_notMem hp' _).symm
  have ht : Tendsto (fun m => ∫ p in D m ×ˢ D m, |H (g p)|) atTop (𝓝 0) := by
    rw [integral_zero] at ht'
    exact ht'.congr fun m => integral_indicator ((hD m).prod (hD m))
  obtain ⟨m,hm⟩ := ((ht.const_mul ((2:ℝ)^A.n)).eventually_le_const
    (by simpa only [mul_zero] using hε)).exists
  refine ⟨m,?_⟩
  filter_upwards [hDom,Tendsto.eventually_le_const zero_lt_one h.fine] with k hk ha
  rw [part_square (b k) ha]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hm
  have hF : Integrable (fun p => Integral.sample (b k) (a k) (z k) l (g p) *
      tests (a k) f (g p)) volume :=
    hgp.integrable_comp_of_integrable (Integral.row hS (b k) ha (z k) l f).1
  apply integral_mono_ae hF.integrableOn hI.integrableOn
  apply ae_restrict_of_ae
  filter_upwards [hgp.quasiMeasurePreserving.ae (ae_injective_config (A.n+A.n))] with p hp
  have hstrong := hk l (g p) hp
  rw [Real.norm_eq_abs] at hstrong
  exact (le_abs_self _).trans (hstrong.trans (le_abs_self _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible
end
