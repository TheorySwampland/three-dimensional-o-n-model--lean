module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Mass

/-! Changing the root of a marked circle. Cutting at the second point gives two links.
Swapping their order leaves the times unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Finset MeasureTheory Filter
open Graph.Bridge
open scoped Classical ENNReal Topology

variable {I E V : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}

theorem path_nonneg (hJ : ∀ e, 0 ≤ J e) (y z : I) : ∀ᵐ T ∂path u v hJ i j y z, 0 ≤ T :=
  (withDensity_absolutelyContinuous _ _).ae_le (link_nonneg hJ y z)

theorem path_below (hJ : ∀ e, 0 ≤ J e) (y z : I) :
    ∀ᵐ T ∂path u v hJ i j y z, ∀ a, T a ≤ 1 := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [raw_below (graph u v J hJ) (Pi.single y 1) (Pi.single z 1)] with T hT a
  exact (hT a).le

theorem path_exchange (hJ : ∀ e, 0 ≤ J e) (y z : I) :
    (path u v hJ i j y y).withDensity (fun T => ENNReal.ofReal (T z)) =
    (path u v hJ i j z z).withDensity (fun T => ENNReal.ofReal (T y)) := by
  refine Measure.ext_of_lintegral _ fun A hA => ?_
  let F := fun T => density (graph u v J hJ) i j T * A T
  have hm : Measurable F := (measurable_density _ _ _).mul hA
  have h0 (T) (hT : T ∉ below 1) : F T = 0 := by
    simp [F, density, hT]
  have he (a b : I) :
      ∫⁻ T, A T ∂(path u v hJ i j a a).withDensity (fun T => ENNReal.ofReal (T b)) =
        ∫⁻ T, ∫⁻ S, F (T + S) ∂link u v hJ b a ∂link u v hJ a b := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_pi_apply b).ennreal_ofReal hA, path,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_density _ _ _)
        ((measurable_pi_apply b).ennreal_ofReal.mul hA), ← link_cut hJ a a b hm h0]
    exact lintegral_congr fun _ => mul_left_comm _ _ _
  rw [he, he, lintegral_lintegral_swap]
  · exact lintegral_congr fun _ => lintegral_congr fun _ => by rw [add_comm]
  · exact (hm.comp (measurable_fst.add measurable_snd)).aemeasurable

theorem integral_exchange (hJ : ∀ e, 0 ≤ J e) (y z : I) (F : (I → ℝ) → ℝ) :
    ∫ T, T z * F T ∂path u v hJ i j y y = ∫ T, T y * F T ∂path u v hJ i j z z := by
  have he (a b : I) : ∫ T, F T ∂(path u v hJ i j a a).withDensity (fun T => ENNReal.ofReal (T b)) =
      ∫ T, T b * F T ∂path u v hJ i j a a := by
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_pi_apply b).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [path_nonneg (u := u) (v := v) (i := i) (j := j) hJ a a] with T ht
    rw [smul_eq_mul, ENNReal.toReal_ofReal (ht b)]
  rw [← he, ← he, path_exchange hJ y z]

variable [Fintype V]

theorem root_exchange [DecidableEq V] (hJ : ∀ e, 0 ≤ J e) (x : V → I) (m r : V) :
    ∫ T, ∏ l ∈ univ.erase m, T (x l) ∂path u v hJ i j (x m) (x m) =
      ∫ T, ∏ l ∈ univ.erase r, T (x l) ∂path u v hJ i j (x r) (x r) := by
  by_cases h : r = m
  · rw [h]
  simp_rw [← mul_prod_erase (univ.erase m) _ (mem_erase.mpr ⟨h, mem_univ r⟩),
    ← mul_prod_erase (univ.erase r) _ (mem_erase.mpr ⟨Ne.symm h, mem_univ m⟩), erase_right_comm]
  exact integral_exchange hJ (x m) (x r) _

/-- The sum of the permutations with one cycle gives the rooted integral at any mark. -/
theorem mass_root [LinearOrder V] [Nontrivial V] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)
    (x : V → I) (r : V) :
    ∑ σ ∈ wheels univ, mass u v hJ i j x σ =
      ∫ T, ∏ l ∈ univ.erase r, T (x l) ∂path u v hJ i j (x r) (x r) := by
  let m := (univ : Finset V).min' univ_nonempty
  rw [← root_exchange hJ x m r]
  have h1 := mass_wheels (u := u) (v := v) hij hJ x m fun l => min'_le _ _ (mem_univ l)
  rw [← Complex.ofReal_inj, h1, ← integral_complex_ofReal]
  simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
