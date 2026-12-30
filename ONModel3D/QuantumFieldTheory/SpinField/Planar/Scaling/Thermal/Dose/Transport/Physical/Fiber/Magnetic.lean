module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Magnetic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Cover

/-! The vectors of the physical fiber as vectors of the physical space. The magnetic
vectors are the real vectors fixed by the magnetic projection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {C : Conjugation H} {K m : H →L[ℂ] H}

/-- An operator among the multiplier projections that vanishes on the cone vanishes. -/
private theorem zero_of_cone (h : Heated M D P C K m) {A : H →L[ℂ] H} (hA : ∀ x ∈ P, A x = 0) : A = 0 := by
  obtain ⟨X, Y, ⟨B⟩⟩ := h.board
  have h₁ : B.flat A = 0 := zero_of_positive fun f hf => by
    refine B.E.injective ?_
    rw [B.flat_apply, map_zero]
    exact hA _ ((B.cone f).mpr hf)
  refine B.E.conjStarAlgEquiv.symm.injective ?_
  change B.flat A = B.E.conjStarAlgEquiv.symm 0
  rw [h₁, map_zero]

/-- A part whose ground vector is killed by a multiplier projection is killed by it. -/
private theorem part_orthogonal (h : Heated M D P C K m) {v : H} {d : ℝ} {e q : H →L[ℂ] H} (hv : Bottom D P K v d e)
    (hq : q ∈ D) (h₁ : q * q = q) (h₂ : q.adjoint = q) (hm : q v = 0) : e * q = 0 := by
  refine zero_of_cone h fun x hx => ?_
  by_contra hne
  have h₃ := hv.strict (q x) (h.projection_keeps hq h₁ h₂ x hx) hne
  have h₄ : ⟪e (q x), v⟫_ℂ = 0 := by
    have h₅ := e.adjoint_inner_left v (q x)
    rw [hv.adjoint, hv.own] at h₅
    have h₆ := q.adjoint_inner_left v x
    rw [h₂, hm, inner_zero_right] at h₆
    rw [h₅, h₆]
  rw [h₄] at h₃
  exact lt_irrefl _ h₃

/-- The ground vector determines its part. -/
theorem Bottom.same (h : Heated M D P C K m) {v : H} {d d' : ℝ} {e e' : H →L[ℂ] H} (hv : Bottom D P K v d e)
    (hv' : Bottom D P K v d' e') : e = e' := by
  have key {d d' : ℝ} {e e' : H →L[ℂ] H} (hv : Bottom D P K v d e) (hv' : Bottom D P K v d' e') : e = e * e' := by
    have hc : Commute e e' := VonNeumannAlgebra.mem_commutant_iff.mp (h.masa.ge hv'.mem) e hv.mem
    have hq : e * (1 - e') = 0 := part_orthogonal h hv (sub_mem (one_mem D) hv'.mem)
      (by rw [sub_mul, one_mul, mul_sub, mul_one, hv'.idem, sub_self, sub_zero])
      (by rw [map_sub, hv'.adjoint]; congr 1; exact star_one _)
      (by change v - e' v = 0; rw [hv'.own, sub_self])
    rw [mul_sub, mul_one] at hq
    exact sub_eq_zero.mp hq
  have hc : Commute e e' := VonNeumannAlgebra.mem_commutant_iff.mp (h.masa.ge hv'.mem) e hv.mem
  rw [key hv hv', hc.eq, ← key hv' hv]

variable (h : Heated M D P C K m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

/-- A vector of the fiber as a vector of the physical space. -/
noncomputable def value (x : (fiber h I hI).E) : H := (show realPart C from x).val

theorem value_add (x y) : value h I hI (x + y) = value h I hI x + value h I hI y := by rfl
theorem value_smul (c : ℝ) (x) : value h I hI (c • x) = (c : ℂ) • value h I hI x := (Complex.coe_smul c _).symm
theorem value_norm (x) : ‖value h I hI x‖ = ‖x‖ := by rfl
theorem value_real (x) : C.act (value h I hI x) = value h I hI x := (show realPart C from x).property
theorem value_onto {y : H} (hy : C.act y = y) : ∃ x, value h I hI x = y := ⟨(⟨y, hy⟩ : realPart C), rfl⟩
theorem value_inner (x y : (fiber h I hI).E) : ⟪x, y⟫_ℝ = (⟪value h I hI x, value h I hI y⟫_ℂ).re := by rfl
theorem value_heat (x) : value h I hI ((fiber h I hI).heat x) = K (value h I hI x) := by rfl
theorem value_positive (x) : x ∈ (fiber h I hI).positive ↔ value h I hI x ∈ P := Iff.rfl
theorem value_invariant (x) : x ∈ (fiber h I hI).invariant ↔ value h I hI x ∈ I := Iff.rfl

theorem value_magnetic (x : (fiber h I hI).E) :
    x ∈ (fiber h I hI).magnetic ↔ m (value h I hI x) = value h I hI x := by
  let y : H := value h I hI x
  rw [Selection.Threshold.Fiber.mem_magnetic]
  constructor
  · intro hx
    obtain ⟨X, Y, ⟨B⟩⟩ := h.board
    have hz : y - m y = 0 := by
      refine covered B h.masa h.keeps h.adjoint h.compact h.pos h.mem h.commute ?_ fun v d e hv hmv => ?_
      · rw [map_sub, show m (m y) = m y from DFunLike.congr_fun h.idem y, sub_self]
      · let χ : Charge D P K m := ⟨v, ⟨d, e, hv⟩, hmv⟩
        have hb := χ.property.1.choose_spec.choose_spec
        have h₁ : χ.property.1.choose_spec.choose y = 0 := congrArg (value h I hI) (hx χ)
        rw [← hv.same h hb] at h₁
        have h₂ : e (m y) = 0 := DFunLike.congr_fun (part_orthogonal h hv h.mem h.idem h.symmetric hmv) y
        rw [map_sub, h₁, h₂, sub_zero]
    exact (sub_eq_zero.mp hz).symm
  · intro hx χ
    have hχ : m (show Charge D P K m from χ).val = 0 := (show Charge D P K m from χ).property.2
    have hb := (show Charge D P K m from χ).property.1.choose_spec.choose_spec
    refine Subtype.ext ?_
    change (show Charge D P K m from χ).property.1.choose_spec.choose y = 0
    have h₁ : (show Charge D P K m from χ).property.1.choose_spec.choose (m y) = 0 :=
      DFunLike.congr_fun (part_orthogonal h hb h.mem h.idem h.symmetric hχ) y
    rwa [show m y = y from hx] at h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
