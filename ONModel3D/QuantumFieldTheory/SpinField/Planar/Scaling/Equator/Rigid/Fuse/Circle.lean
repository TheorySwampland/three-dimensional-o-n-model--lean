module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse.Ratio

/-! Place both ends of a short dipole on a fixed circle of the
inversion. They change neither the weight nor the configuration of
the old legs under inversion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse

open Critical Critical.Interaction Filter
open QFTInfra.Foundation (Config Point)
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (positions inv_bijective)
open scoped Topology

variable {n : ℕ} {x : Config 2 n} {a b : Point 2}

theorem circle (x : Config 2 n) :
    ∃ a : Point 2, radius a = 1 ∧ (∀ i, a ≠ x i) ∧ ∃ᶠ b in 𝓝[≠] a, radius b = 1 := by
  let z (t : ℝ) : Point 2 := ![t, Real.sqrt (1 - t^2), 0]
  have hz : Continuous z := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_id
    · exact (continuous_const.sub (continuous_id.pow 2)).sqrt
    · exact continuous_const
  have hr (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : radius (z t) = 1 := by
    have hp : 0 ≤ 1 - t^2 := sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2.le)
    simp [radius, z, Fin.sum_univ_succ, Real.sq_sqrt hp]
  obtain ⟨t, ht, hx⟩ := (Set.Ioo_infinite (zero_lt_one : (0:ℝ) < 1)).exists_notMem_finite
    (Set.finite_range (fun i => x i 0))
  refine ⟨z t, hr t ht, fun i h => hx ⟨i, (congrFun h 0).symm⟩, ?_⟩
  have hm : Tendsto z (𝓝[≠] t) (𝓝[≠] z t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hz.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact fun h => hu (congrFun h 0)
  apply hm.frequently
  have hu : ∀ᶠ u in 𝓝[≠] t, u ∈ Set.Ioo 0 1 := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)
  exact (hu.mono hr).frequently

theorem invert (ha : radius a = 1) : UniqueCFT.Kelvin.inv a = a := by
  change (radius a ^ 2)⁻¹ • a = a
  rw [ha, one_pow, inv_one, one_smul]

theorem apart (ha : radius a = 1) (hx : ∀ i, a ≠ x i) : ∀ i, a ≠ positions x i := by
  intro i he
  exact hx i (inv_bijective.1 ((invert ha).trans he))

theorem nonzero (ha : radius a = 1) : a ≠ 0 := by
  rintro rfl
  simp [radius] at ha

theorem away_prepend (ha : radius a = 1) (hb : radius b = 1) (hx : Away x) :
    Away (prepend a b x) := by
  intro i
  cases i using Fin.cases
  · exact nonzero ha
  case succ i =>
    cases i using Fin.cases
    · exact nonzero hb
    case succ i => exact hx i

theorem inversion_prepend (ha : radius a = 1) (hb : radius b = 1) :
    positions (prepend a b x) = prepend a b (positions x) := by
  change UniqueCFT.Kelvin.inv ∘ prepend a b x = _
  rw [prepend_map, invert ha, invert hb]
  rfl

theorem weight_prepend (ha : radius a = 1) (hb : radius b = 1) (Δ : ℝ) :
    FirstZero.Ball.weight Δ (prepend a b x) = FirstZero.Ball.weight Δ x := by
  simp only [FirstZero.Ball.weight, prepend, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ha, hb,
    Real.one_rpow, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse
