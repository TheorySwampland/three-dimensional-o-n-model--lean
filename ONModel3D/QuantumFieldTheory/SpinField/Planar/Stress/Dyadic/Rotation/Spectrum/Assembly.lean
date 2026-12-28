module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Gelfand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Measure
public import Mathlib.Topology.UrysohnsLemma

/-! # Scalar moment measures and full support of the joint spectrum -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate


open scoped ComplexOrder

universe u

variable {ν : Grid.Law} {t : Fin 3} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : Layer ν t H} {K : Type*} [TopologicalSpace K] [CompactSpace K]

namespace Model

variable (D : Model L K)

def level : C(K, ℝ) :=
  ⟨fun z => (D.time z).re, Complex.continuous_re.comp D.time.continuous⟩

theorem level_cast (z : K) : (D.level z : ℂ) = D.time z := by
  have he : star D.time = D.time := by
    apply D.faithful
    rw [map_star, D.transfer, L.T_star]
  exact Complex.conj_eq_iff_re.mp (DFunLike.congr_fun he z)

theorem level_nonneg (z : K) : 0 ≤ D.level z := by
  have h : 0 ≤ D.time z :=
    spectrum_nonneg_of_nonneg L.T_positive.nonneg (D.spectral z)
  exact (Complex.le_def.mp h).1

theorem level_le (z : K) : D.level z ≤ 1 :=
  (Complex.re_le_norm _).trans ((spectrum.norm_le_norm_of_mem (D.spectral z)).trans L.T_norm)

theorem phase_zero (z : K) : D.phase 0 z = 1 := by
  have h : D.phase 0 = 1 := D.faithful (by rw [D.shift, L.U_zero, map_one])
  rw [h, ContinuousMap.one_apply]

theorem phase_add (v w : Site) (z : K) :
    D.phase (v + w) z = D.phase v z * D.phase w z := by
  have h : D.phase (v + w) = D.phase v * D.phase w :=
    D.faithful (by rw [map_mul, D.shift, D.shift, D.shift, L.U_add])
  rw [h, ContinuousMap.mul_apply]

theorem phase_neg (v : Site) (z : K) : D.phase (-v) z = conj (D.phase v z) := by
  have h : D.phase (-v) = star (D.phase v) :=
    D.faithful (by rw [map_star, D.shift, D.shift, L.U_star])
  exact DFunLike.congr_fun h z

theorem phase_norm (v : Site) (z : K) : ‖D.phase v z‖ = 1 := by
  have h := D.phase_add (-v) v z
  rw [D.phase_neg, neg_add_cancel, D.phase_zero] at h
  have he := congrArg norm h
  rw [norm_one, norm_mul, Complex.norm_conj] at he
  nlinarith [norm_nonneg (D.phase v z)]

theorem phase_update (v : Site) (z : K) :
    D.phase (Function.update v t 0) z = D.phase v z :=
  DFunLike.congr_fun (D.faithful (by rw [D.shift, D.shift, L.U_update])) z

variable [T2Space K] [MeasurableSpace K] [BorelSpace K]

theorem moment (v : H) (n : ℕ) (x : Site) :
    (∫ z, (D.level z : ℂ)^n * D.phase x z ∂Coordinate.law D.rep v) =
      ⟪v, (L.T^n * L.U x) v⟫_ℂ := by
  have he := Coordinate.integral D.rep v (D.time^n * D.phase x)
  rw [map_mul, map_pow, D.transfer, D.shift] at he
  simpa only [D.level_cast, ContinuousMap.mul_apply, ContinuousMap.pow_apply] using he

theorem full_support {s : Set K} (hs : IsClosed s)
    (hv : ∀ w, ∀ᵐ z ∂Coordinate.law D.rep (L.V w), z ∈ s) (z : K) : z ∈ s := by
  by_contra hz
  obtain ⟨g, hg, hz', _⟩ := exists_continuous_zero_one_of_isClosed hs
    (isClosed_singleton (x := z)) (Set.disjoint_singleton_right.mpr hz)
  let f : C(K, ℂ) := ⟨fun y => (g y : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have he : D.rep f = 0 := by
    apply ContinuousLinearMap.ext_on L.dense
    rintro _ ⟨w,rfl⟩
    change D.rep f (L.V w) = 0
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← Coordinate.integralSquare,
      ← Coordinate.integral]
    apply integral_eq_zero_of_ae
    filter_upwards [hv w] with y hy
    have h : f y = 0 := by
      change (g y : ℂ) = 0
      rw [show g y = 0 from hg hy, Complex.ofReal_zero]
    simp only [ContinuousMap.mul_apply, h, mul_zero, Pi.zero_apply]
  have h : f z = 0 := DFunLike.congr_fun (D.faithful (he.trans (map_zero D.rep).symm)) z
  change (g z : ℂ) = 0 at h
  rw [show g z = 1 from hz' (Set.mem_singleton _), Complex.ofReal_one] at h
  exact one_ne_zero h

def joint : Joint L K where
  level := D.level
  chi := D.phase
  level_nonneg := D.level_nonneg
  level_le := D.level_le
  chi_zero := D.phase_zero
  chi_add := D.phase_add
  chi_neg := D.phase_neg
  chi_norm := D.phase_norm
  chi_update := D.phase_update
  rep := D.rep
  faithful := D.faithful
  transfer := by
    have he : (⟨fun z => (D.level z : ℂ), Complex.continuous_ofReal.comp D.level.continuous⟩ :
        C(K, ℂ)) = D.time := ContinuousMap.ext D.level_cast
    rw [he, D.transfer]
  shift := D.shift
  μ v := Coordinate.law D.rep v
  finite _ := inferInstance
  integral v f := Coordinate.integral D.rep v f
  moment := D.moment
  support := D.full_support

end Model

theorem Layer.exists_joint (L : Layer ν t H) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : MeasurableSpace K) (_ : BorelSpace K), Nonempty (Joint L K) := by
  obtain ⟨J, τ, hc, ht, ⟨D⟩⟩ := L.exists_model
  let _ : MeasurableSpace J := borel J
  have hb : BorelSpace J := ⟨rfl⟩
  exact ⟨J, τ, hc, ht, inferInstance, hb, ⟨D.joint⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
