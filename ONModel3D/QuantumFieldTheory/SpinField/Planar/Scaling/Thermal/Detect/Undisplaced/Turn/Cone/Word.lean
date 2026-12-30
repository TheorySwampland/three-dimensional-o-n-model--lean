module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Cone.Pinch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input

/-! Words of spin operators between two cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Cone

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Cone

section

variable {β : ℝ}

open NonGaussian
open scoped InnerProductSpace
open scoped CStarAlgebra ComplexConjugate
variable {K H : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C R : ℝ} {z t x y : ℂ}

variable {ν : Grid.Law} {a j k : Fin 3} {L : Spectrum.Layer ν a H}
    {D : Modes K C R} {π : Rep K H} {A γ η : ℝ}

/-- The full-space sandwich descends to the low-energy subspace with
the same constant, simultaneously in both colors. -/
theorem Pinch.Rows.cut {B : ℝ} (h : Pinch.Rows ν B) (hν : Row β ν)
    (hB : 0 < B) (L : Spectrum.Layer ν a H) (hcut : Spectrum.Cut L j k D π) :
    Magnetic ν (Real.sqrt (2*B)) (D.heat π) L.M := by
  have hm := (Pinch.Rows.magnetic h) hν hB L.dense L.T_positive.isSelfAdjoint L.M_star L.realizes
  exact hm.compress D π hcut.heat_left hcut.heat_right

end

section

variable {β : ℝ}

open Critical NonGaussian Threshold Real

variable {ν : Grid.Law} {R γ η b : ℝ} {s : ℕ}

theorem magneticUnit_sq (hν : Row β ν) (hR : 0 < R) :
    magneticUnit ν R ^ 2 = R^3 / boxSum ν (2 * ⌊R⌋₊) := by
  have ht := hν.boxSum_pos (2 * ⌊R⌋₊)
  rw [magneticUnit, Grid.normalization, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem magneticUnit_mul_density (hν : Row β ν)
    (hR : 0 < R) (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ R) :
    magneticUnit ν R * sqrt (Threshold.boxDensity ν s) ≤ (R/s) ^ (3/2:ℝ) := by
  have hb : boxSum ν s ≤ boxSum ν (2 * ⌊R⌋₊) :=
    hν.boxSum_mono (by have := Nat.le_floor hs'; omega)
  have ht := hν.boxSum_pos (2 * ⌊R⌋₊)
  have hpos : (0:ℝ) < s := by exact_mod_cast hs
  have hd := hν.boxDensity_pos hs
  apply (sq_le_sq₀ (mul_nonneg (magneticUnit_nonneg ν hR.le) (sqrt_nonneg _))
    (by positivity)).mp
  rw [mul_pow, magneticUnit_sq hν hR, Real.sq_sqrt hd.le, Threshold.boxDensity,
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ R/s), Nat.cast_two,
    show (3/2:ℝ)*2 = (3:ℕ) by norm_num, Real.rpow_natCast, div_pow]
  field_simp
  exact hb

end

section

variable {β : ℝ}

open scoped CStarAlgebra ComplexConjugate
variable {K H : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C R : ℝ} {z t x y : ℂ}

open NonGaussian Threshold Real

variable {ν : Grid.Law} {A γ η b : ℝ}

theorem unit_le_leg (hν : Row β ν) (hR : 0 < R)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hη : 0 < η) (hη' : η ≤ 1) (hA : 0 ≤ A)
    (hh : 64 ≤ R * γ * η * exp (-|b|)) :
    magneticUnit ν R * (A * sqrt (Threshold.boxDensity ν (reserve R γ η b))) ≤ leg A γ η b := by
  have hs := reserve_le_scale hR hγ hγ' hη hη' b
  have he := (magneticUnit_mul_density hν hR (reserve_pos hh) hs).trans
    (reserve_power hR hγ hη hh)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left he hA).trans_eq (by unfold leg; ring)

omit [CompleteSpace H] in
theorem Magnetic.normalized {U : ℕ → H →L[ℂ] H} {M : Fin 2 → H →L[ℂ] H}
    (hm : Magnetic ν A U M) (hν : Row β ν) (hR : 0 < R)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hη : 0 < η) (hη' : η ≤ 1) (hA : 0 ≤ A)
    (hh : 64 ≤ R * γ * η * exp (-|b|)) (i : Fin 2) :
    let s := reserve R γ η b
    ‖U s * ((magneticUnit ν R : ℂ) • M i) * U s‖ ≤ leg A γ η b := by
  intro s
  rw [mul_smul_comm, smul_mul_assoc, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (magneticUnit_nonneg ν hR.le)]
  exact (mul_le_mul_of_nonneg_left (hm i s (reserve_pos hh))
    (magneticUnit_nonneg ν hR.le)).trans (unit_le_leg hν hR hγ hγ' hη hη' hA hh)

end

section

variable {β : ℝ}

open NonGaussian
open scoped InnerProductSpace
open scoped CStarAlgebra ComplexConjugate
variable {K H : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C R : ℝ} {z t x y : ℂ}

variable {ν : Grid.Law} {a j k : Fin 3} {L : Spectrum.Layer ν a H}
    {D : Modes K C R} {π : Rep K H} {A γ η : ℝ}

theorem magneticUnit_le (hν : Row β ν) (hR : 1 ≤ R) :
    magneticUnit ν R ≤ R ^ (3/2:ℝ) := by
  have hr := zero_lt_one.trans_le hR
  have hs : 1 ≤ boxSum ν (2 * ⌊R⌋₊) :=
    Critical.one_le_susceptibility (ν := ν) (hν.twoPoint_nonneg) _
  apply (sq_le_sq₀ (magneticUnit_nonneg ν hr.le) (by positivity)).mp
  rw [magneticUnit_sq hν hr, ← Real.rpow_mul_natCast hr.le, Nat.cast_two,
    show (3/2:ℝ)*2 = (3:ℕ) by norm_num, Real.rpow_natCast]
  exact div_le_self (by positivity) hs

private theorem sandwich {B : Type*} [NormedRing B]
    {Q F G U V W : B} {d : ℝ} (hd : 0 ≤ d) (hq : ‖Q‖ ≤ 1)
    (hf : ‖Q * F * Q‖ ≤ d) (hg : ‖Q * G * Q‖ ≤ d)
    (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (hw : ‖W‖ ≤ 1) :
    ‖(Q * U * Q) * (F * ((Q * V * Q) * (G * (Q * W * Q))))‖ ≤ d^2 := by
  have h₁ := (norm_mul_le Q U).trans ((mul_le_of_le_one_left (norm_nonneg _) hq).trans hu)
  have h₂ := (norm_mul_le W Q).trans ((mul_le_of_le_one_left (norm_nonneg _) hw).trans hq)
  have h₃ := (norm_mul_le (Q*G*Q) (W*Q)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h₂).trans hg)
  have h₄ := (norm_mul_le V (Q*G*Q*(W*Q))).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hv).trans h₃)
  have h₅ := (norm_mul_le (Q*F*Q) _).trans (mul_le_mul hf h₄ (norm_nonneg _) hd)
  have h₆ := (norm_mul_le (Q*U) _).trans ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans h₅)
  simpa only [sq, mul_assoc] using h₆

theorem Magnetic.pair_le (hm : Magnetic ν A (D.heat π) L.M)
    (hν : Row β ν) (hA : 0 < A)
    (hr : Range C R γ η z) (i j : Fin 2)
    {u v w r s q : ℂ} (h₁ : Gap γ η z t x y) (h₂ : Gap γ η z u v w)
    (h₃ : Gap γ η z r s q) :
    ‖D.transfer π z t x y * (((magneticUnit ν R : ℂ) • L.M i) *
      (D.transfer π z u v w * (((magneticUnit ν R : ℂ) • L.M j) *
        D.transfer π z r s q)))‖ ≤ leg A γ η z.im ^ 2 := by
  let m := reserve R γ η z.im
  rw [D.split π m z t x y, D.split π m z u v w, D.split π m z r s q]
  exact sandwich (hr.leg_nonneg hA.le) (D.norm_heat_le π m)
    ((Magnetic.normalized hm) hν hr.hR hr.hγ hr.hγ' hr.hη hr.hη' hA.le hr.hh i)
    ((Magnetic.normalized hm) hν hr.hR hr.hγ hr.hγ' hr.hη hr.hη' hA.le hr.hh j)
    (D.norm_block_le π hr.hC hr.hR h₁.space hr.hb h₁.last (hr.slope h₁))
    (D.norm_block_le π hr.hC hr.hR h₂.space hr.hb h₂.last (hr.slope h₂))
    (D.norm_block_le π hr.hC hr.hR h₃.space hr.hb h₃.last (hr.slope h₃))

end

section

variable {β : ℝ}

open NonGaussian Angular
open scoped InnerProductSpace
open scoped CStarAlgebra ComplexConjugate
variable {K H : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C R : ℝ} {z t x y : ℂ}

variable {ν : Grid.Law} {a j k : Fin 3} {L : Spectrum.Layer ν a H}
    {D : Modes K C R} {π : Rep K H} {A γ η : ℝ}

omit [CompactSpace K] in
theorem Magnetic.one_le (hm : Magnetic ν A (D.heat π) L.M)
    (hν : Row β ν) (hA : 0 < A)
    (hr : Range C R γ η z) (i : Fin 2) :
    let Q := D.heat π (reserve R γ η z.im)
    ‖Q * ((magneticUnit ν R : ℂ) • L.M i) * Q‖ ≤ leg A γ η z.im :=
  (Magnetic.normalized hm) hν hr.hR hr.hγ hr.hγ' hr.hη hr.hη' hA.le hr.hh i

private theorem vac_le (hc : Spectrum.Cut L j k D π) (s : ℕ) (F : H →L[ℂ] H) :
    ‖⟪L.vac, F L.vac⟫_ℂ‖ ≤ ‖D.heat π s * F * D.heat π s‖ := by
  let Q := D.heat π s
  have hsym : IsSelfAdjoint Q := D.heat_star π s
  have hh : ⟪L.vac,(Q * F * Q) L.vac⟫_ℂ = ⟪L.vac,F L.vac⟫_ℂ := by
    change ⟪L.vac, Q (F (Q L.vac))⟫_ℂ = _
    have he : ⟪Q L.vac,F (Q L.vac)⟫_ℂ = ⟪L.vac,Q (F (Q L.vac))⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsym) _ _
    rw [← he, show Q L.vac = L.vac from hc.heat_vac s]
  rw [← hh]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [L.vac_norm, one_mul]
  simpa only [L.vac_norm,mul_one] using (Q*F*Q).le_opNorm L.vac

theorem Magnetic.chain_le {α : Type*} (hm : Magnetic ν A (D.heat π) L.M)
    (hν : Row β ν) (hA : 0 < A)
    (hc : Spectrum.Cut L j k D π) (hr : Range C R γ η z)
    (l : α → Fin 2) {t x y : α → α → ℂ} {p : List α}
    (hp : p.Pairwise (fun u v => Gap γ η z (t u v) (x u v) (y u v))) :
    ‖⟪L.vac, chain (fun i => (magneticUnit ν R : ℂ) • L.M (l i))
      (fun u v => D.transfer π z (t u v) (x u v) (y u v)) p L.vac⟫_ℂ‖ ≤
      leg A γ η z.im ^ p.length := by
  by_cases hp' : p = []
  · subst p
    simp [inner_self_eq_norm_sq_to_K, L.vac_norm]
  let s := reserve R γ η z.im
  let Q := D.heat π s
  let T := fun u v => D.block π s z (t u v) (x u v) (y u v)
  let F := fun i => (magneticUnit ν R : ℂ) • L.M (l i)
  have he : (fun u v => D.transfer π z (t u v) (x u v) (y u v)) =
      fun u v => Q * T u v * Q := by
    funext u v
    exact D.split π s z _ _ _
  rw [he]
  refine (vac_le hc s _).trans ?_
  rw [chain_compress F T Q hp']
  exact chain_norm hp' (hr.leg_nonneg hA.le) (fun i _ => (Magnetic.one_le hm) hν hA hr (l i))
    (hp.imp (fun hg => hr.block_le D π hg))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Cone
end
