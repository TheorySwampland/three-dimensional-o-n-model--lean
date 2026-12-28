module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Vacuum

/-! # Heat compression and the high-energy remainder at integer lattice steps -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate


namespace Joint

variable {ν : Grid.Law} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {L : Layer ν t H}
    {R : ℝ} {j k : Fin 3}

variable (J : Joint L K)

def P (R : ℝ) := Region.P J.rep (J.band R)

def repLow (R : ℝ) : Cone.Rep (J.band R) H := Region.restrict J.rep (J.band_closed R)

theorem rep_one (R : ℝ) : J.repLow R 1 = J.P R := Region.restrict_one _ _

def base : C(K, ℂ) := ⟨fun z => J.level z, Complex.continuous_ofReal.comp J.level.continuous⟩

theorem base_rep : J.rep J.base = L.T := J.transfer

theorem base_nonexpanding (z : K) : ‖J.base z‖ ≤ 1 := by
  change ‖(J.level z : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (J.level_nonneg _)]
  exact J.level_le _

theorem projection_vac (hR : 1 ≤ R) : J.P R L.vac = L.vac := by
  rw [P, Region.P, Submodule.starProjection_eq_self_iff, Region.mem_space]
  intro f hf
  refine vanishes_on_fixed J.rep.toNonUnitalStarAlgHom
    (show J.rep J.base L.vac = L.vac by rw [J.base_rep, L.T_vac])
    J.base_nonexpanding (f := f) ?_
  intro z hz
  apply hf
  change ‖(J.level z : ℂ)‖ = 1 at hz
  rw [Complex.norm_real, Real.norm_of_nonneg (J.level_nonneg _)] at hz
  change Real.exp _ ≤ J.level z
  rw [hz, Real.exp_le_one_iff, neg_nonpos]
  exact Real.rpow_nonneg (by positivity) _

theorem heat (hR : 1 ≤ R) (hj : J.Axial j) (hk : J.Axial k) (s : ℕ) :
    (J.modes hR hj hk).heat (J.repLow R) s = L.T ^ s * J.P R := by
  rw [← J.base_rep, ← map_pow]
  apply Region.restrict_eq
  intro z
  change ((J.base^s) z.val) = (Real.exp (-(s * J.energy R z)) : ℂ)
  rw [ContinuousMap.pow_apply, ← mul_neg, Real.exp_natCast_mul,
    J.exp_energy, Complex.ofReal_pow]
  rfl

theorem P_heat (R : ℝ) (s : ℕ) : J.P R * L.T ^ s = L.T ^ s * J.P R := by
  rw [← J.base_rep, ← map_pow]
  exact Region.commute _ _ _

def clipped (R : ℝ) : C(K, ℂ) :=
  ⟨fun z => (min (J.level z) (Real.exp (-(R ^ (-(1/4 : ℝ))))) : ℝ),
    Complex.continuous_ofReal.comp (J.level.continuous.min continuous_const)⟩

theorem norm_clipped (R : ℝ) (n : ℕ) (x : Site) :
    ‖J.clipped R ^ n * J.chi x‖ ≤ Real.exp (-(n : ℝ) * R ^ (-(1/4 : ℝ))) := by
  rw [neg_mul, ← mul_neg, Real.exp_natCast_mul]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  rw [ContinuousMap.mul_apply, ContinuousMap.pow_apply, norm_mul, J.chi_norm,
    mul_one, norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  change ‖((min (J.level z) (Real.exp _) : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_of_nonneg
    (le_min (J.level_nonneg z) (Real.exp_pos _).le)]
  exact min_le_right _ _

theorem high (R : ℝ) (n : ℕ) (x : Site) :
    ‖L.T ^ n * L.U x - L.T ^ n * L.U x * J.P R‖ ≤
      Real.exp (-(n : ℝ) * R ^ (-(1/4 : ℝ))) := by
  let f := J.base ^ n * J.chi x
  let g := J.clipped R ^ n * J.chi x
  have hf : J.rep f = L.T ^ n * L.U x := by
    unfold f
    rw [map_mul, map_pow, J.base_rep, J.shift]
  have he : J.P R * J.rep (f - g) = J.rep (f - g) := by
    apply Region.range_restriction
    intro z hz
    have h : J.level z ≤ Real.exp (-(R ^ (-(1/4 : ℝ)))) := (not_le.mp hz).le
    simp only [ContinuousMap.sub_apply, f, g, ContinuousMap.mul_apply,
      ContinuousMap.pow_apply, base, clipped, ContinuousMap.coe_mk, min_eq_left h, sub_self]
  have hh : J.P R * J.rep f = J.rep f * J.P R := Region.commute _ _ _
  rw [map_sub, mul_sub, hh] at he
  have he' : J.rep f - J.rep f * J.P R = (1 - J.P R) * J.rep g := by
    rw [sub_mul, one_mul]
    calc
      _ = (J.rep f - J.rep g) - J.rep f * J.P R + J.rep g := by abel
      _ = _ := by rw [← he]; abel
  rw [← hf, he']
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (Region.complement_norm _ _)).trans ?_)
  exact (NonUnitalStarAlgHom.norm_apply_le J.rep.toNonUnitalStarAlgHom g).trans
    (J.norm_clipped R n x)

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
