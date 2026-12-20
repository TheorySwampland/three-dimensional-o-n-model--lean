module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.PlaneVolume

/-! A measurable solid angle and its dependence on the total squared
radius. The formulas use the same open unit cone as the surface law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory Set
open scoped Pointwise ENNReal

variable {N : ℕ+} {i j : Fin N}

def spinCone (A : Set (Spin N)) : Set (SpinSpace N) :=
  Ioo (0 : ℝ) 1 • (Subtype.val '' A)

theorem measurableSet_spinCone {A : Set (Spin N)} (ha : MeasurableSet A) :
    MeasurableSet (spinCone A) := by
  let r : Ioi (0 : ℝ) := ⟨1,one_pos⟩
  have he : spinCone A = (Subtype.val ∘ (homeomorphUnitSphereProd (SpinSpace N)).symm) ''
      (A ×ˢ Iio r) := by
    ext x
    constructor
    · rintro ⟨s,hs,_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨(u,⟨s,hs.1⟩),⟨hu,hs.2⟩,rfl⟩
    · rintro ⟨⟨u,s⟩,⟨hu,hs⟩,rfl⟩
      exact Set.mem_smul.mpr ⟨s.val,⟨s.property,hs⟩,u.val,⟨u,hu,rfl⟩,rfl⟩
  rw [he]
  exact ((MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).comp
    (Homeomorph.measurableEmbedding _)).measurableSet_image' (ha.prod measurableSet_Iio)

theorem norm_mem_spinCone {x : SpinSpace N} {A : Set (Spin N)} (hx : x ∈ spinCone A) :
    ‖x‖ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨r,hr,_,⟨u,_,rfl⟩,rfl⟩ := Set.mem_smul.mp hx
  rwa [norm_smul,Real.norm_of_nonneg hr.1.le,norm_eq_of_mem_sphere u,mul_one]

theorem scaled_mem_spinCone {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (u : Spin N) (A : Set (Spin N)) :
    r • u.val ∈ spinCone A ↔ u ∈ A := by
  constructor
  · intro hu
    obtain ⟨s,hs,_,⟨v,hv,rfl⟩,he⟩ := Set.mem_smul.mp hu
    have hnorm := congrArg norm he
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hr.1.le,Real.norm_of_nonneg hs.1.le,
      norm_eq_of_mem_sphere u,norm_eq_of_mem_sphere v,mul_one,mul_one] at hnorm
    subst s
    exact Subtype.ext ((smul_right_inj hr.1.ne').mp he) ▸ hv
  · exact fun hu => Set.mem_smul.mpr ⟨r,hr,u.val,⟨u,hu,rfl⟩,rfl⟩

def conePoint (i j : Fin N) (x : Transverse i j) (z : Circle) (T : ℝ) : SpinSpace N :=
  assemble i j x ((Real.sqrt (T-‖x‖^2) : ℂ) * z.val)

theorem conePoint_norm (h : i ≠ j) (x : Transverse i j) (z : Circle) {T : ℝ}
    (ht : ‖x‖^2 ≤ T) : ‖conePoint i j x z T‖^2 = T := by
  rw [conePoint,assemble_norm_sq h,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (sub_nonneg.mpr ht)]
  ring

theorem conePoint_smul (h : i ≠ j) (u : Disc i j) (z : Circle) {T : ℝ} (ht : 0 ≤ T) :
    conePoint i j ((Real.sqrt T) • u.val) z T = (Real.sqrt T) • (joinSpin h (u,z)).val := by
  have he : T - ‖Real.sqrt T • u.val‖^2 = T * (1 - ‖u.val‖^2) := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt ht]
    ring
  have ha (c : ℝ) (x : Transverse i j) (y : ℂ) :
      c • assemble i j x y = assemble i j (c • x) (c • y) :=
    ((spinSplit h).symm.map_smul c (WithLp.toLp 2 (x,y))).symm
  rw [conePoint,he,Real.sqrt_mul ht]
  change _ = Real.sqrt T • assemble i j u.val ((discRadius u : ℂ) * z.val)
  rw [ha,Complex.real_smul,discRadius,Complex.ofReal_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
