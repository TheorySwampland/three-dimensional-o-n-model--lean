module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Local
import NonzeroQFT.AngularVolume

/-! Products of nonnegative unit bumps read a continuous density at a
configuration. Continuity on an open neighborhood suffices even if
the density has singularities outside that neighborhood. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Rotation Filter MeasureTheory QFTInfra.Foundation Metric
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt isOpen_setOf_injective_config)
open scoped Topology

variable {n : ℕ} {V : Set (Config 2 n)} {x : Config 2 n}
    {F : ℕ → Fin n → RealTest} {a : ℕ → ℝ}

theorem eventually_separate (hx : Function.Injective x) (hr : Tendsto a atTop (𝓝 0))
    (hb : ∀ j i, IsUnitBumpAt (F j i) (x i) (a j)) :
    ∀ᶠ j in atTop, Separate (F j) := by
  obtain ⟨r,hr₀,_,_,hd⟩ := NonGaussian.Wick.exists_radius (U := fun _ => Set.univ)
    (fun _ => isOpen_univ) hx (fun _ => Set.mem_univ _) zero_lt_one
  filter_upwards [hr.eventually_le_const hr₀] with j hj
  have hs (i) : tsupport ⇑(F j i) ⊆ closedBall (x i) r :=
    closure_minimal ((hb j i).mono hj).support isClosed_closedBall
  exact fun i k hik => (hd hik).mono (hs i) (hs k)

theorem product_limit_open {G : Config 2 n → ℂ} (ho : IsOpen V) (hc : ContinuousOn G V)
    (hx : x ∈ V) (hr : Tendsto a atTop (𝓝 0)) (hb : ∀ j i, IsUnitBumpAt (F j i) (x i) (a j)) :
    Tendsto (fun j => ∫ y, G y * productTest (F j) y) atTop (𝓝 (G x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hnear := Metric.tendsto_nhds.mp (hc.continuousAt (ho.mem_nhds hx)) (ε/2) (half_pos hε)
  obtain ⟨r,hr₀,hball⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (ho.mem_nhds hx) hnear)
  filter_upwards [hr.eventually_le_const hr₀] with j hj
  have hf (i) : IsUnitBumpAt (F j i) (x i) r := (hb j i).mono hj
  let T := productTest (F j)
  have hs : tsupport ⇑T ⊆ closedBall x r := productTest_support hr₀.le hf
  have ht : HasCompactSupport ⇑T :=
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) hs
  have hT := T.continuous.integrable_of_hasCompactSupport (μ := volume) ht
  have hi : Integrable (fun y => G y * T y) := by
    have hG := hc.mono (show tsupport ⇑T ⊆ V from fun _ hy => (hball (hs hy)).1)
    have hh := (hG.mul T.continuous.continuousOn).integrableOn_compact (μ := volume) ht
    exact hh.integrable_of_forall_notMem_eq_zero fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport hy]
  have hm : (∫ y, T y) = 1 := productTest_mass hf
  have hn : (∫ y, ‖T y‖) = 1 := by
    simp only [T,productTest_norm hf]
    rw [integral_fintype_prod_volume_eq_prod]
    simp only [fun i => (hf i).mass,Finset.prod_const_one]
  change dist (∫ y, G y * T y) (G x) < ε
  rw [dist_eq_norm,← mul_one (G x),← hm,← integral_const_mul,← integral_sub hi (hT.const_mul _)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hT.norm.const_mul (ε/2)) ?_) ?_
  · filter_upwards with y
    rw [← sub_mul,norm_mul]
    by_cases hy : T y = 0
    · simp [hy]
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (hball (hs (subset_tsupport _ hy))).2.le (norm_nonneg _)
  · rw [integral_const_mul,hn,mul_one]
    exact half_lt_self hε

theorem product_limit {G : Config 2 n → ℂ} (hc : ContinuousOn G {y | Function.Injective y})
    (hx : Function.Injective x) (hr : Tendsto a atTop (𝓝 0))
    (hb : ∀ j i, IsUnitBumpAt (F j i) (x i) (a j)) :
    Tendsto (fun j => ∫ y, G y * productTest (F j) y) atTop (𝓝 (G x)) :=
  product_limit_open (isOpen_setOf_injective_config 2 n) hc hx hr hb

theorem integrate_limit_open {G : Config 2 n → ℝ} (ho : IsOpen V) (hc : ContinuousOn G V)
    (hx : x ∈ V) (hr : Tendsto a atTop (𝓝 0)) (hb : ∀ j i, IsUnitBumpAt (F j i) (x i) (a j)) :
    Tendsto (fun j => integrate G (F j)) atTop (𝓝 (G x)) := by
  have ht := product_limit_open (G := fun y => (G y : ℂ)) ho
    (Complex.continuous_ofReal.comp_continuousOn hc) hx hr hb
  simpa only [integrate,Function.comp_def,productTest_apply,← Complex.ofReal_mul,
    integral_complex_ofReal,Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp ht

theorem integrate_limit {G : Config 2 n → ℝ} (hc : ContinuousOn G {y | Function.Injective y})
    (hx : Function.Injective x) (hr : Tendsto a atTop (𝓝 0))
    (hb : ∀ j i, IsUnitBumpAt (F j i) (x i) (a j)) :
    Tendsto (fun j => integrate G (F j)) atTop (𝓝 (G x)) :=
  integrate_limit_open (isOpen_setOf_injective_config 2 n) hc hx hr hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
