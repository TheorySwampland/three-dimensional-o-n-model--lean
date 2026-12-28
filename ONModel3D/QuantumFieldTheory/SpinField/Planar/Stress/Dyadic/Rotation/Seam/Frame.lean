module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pair

/-! # The entire coordinate table and its integer values -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open NonGaussian (betaChi)
open QFTInfra.Foundation
open Real (exp)
open Grid (Law)

namespace Frame

variable {ν : Law} {R A N γ η w C : ℝ} {t j : Fin 3} {n : ℕ} (P : Frame ν R A t j)

theorem table_grid (hν : IsFreeBoundaryState betaChi ν)
    (hr : Cone.Range 3 R γ η 0) (he : 4*R^(-(1/8:ℝ)) ≤ γ*η)
    (l : Fin n → Fin 2) (X : Config 2 n) (e : Equiv.Perm (Fin n))
    (hs : ∀ i k : Fin n, i < k → γ*η ≤ X (e k) t - X (e i) t)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hn : 2000 ≤ N) (hR : exp (N^200) ≤ R)
    {p : Fin n × Fin 3 → ℤ} (hp : ∀ i, |(p i:ℝ) / R - X i.1 i.2| ≤ R^(-(1/5:ℝ))) :
    ‖P.table l e w (fun i => (p i:ℂ)/R) - Seam.samples ν R w l p‖ ≤
      (n:ℝ)*magneticUnit ν R^n*exp (-(R * R^(-(1/8:ℝ)) * R^(-(1/4:ℝ)))) := by
  let v : Fin n → Site := fun i a => p (i,a)
  have hgap (i k : Fin n) (hi : i < k) :
      R * R^(-(1/8:ℝ)) ≤ (v (e k) t:ℝ) - v (e i) t := by
    have h := Seam.integer_time hn hR he (hs i k hi) (hp (e i,t)) (hp (e k,t))
    rw [Int.cast_sub] at h
    exact h
  have hr₀ := hr.hR
  have hb := P.lattice_error hν hr l v e (by positivity : 0 < R * R^(-(1/8:ℝ))) hgap
  rw [neg_mul] at hb
  rw [table, Seam.samples, Complex.ofReal_mul w, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hw]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans hb

/-- Sampling the ordered magnetic word at every complex coordinate
near the real table gives the uniform lattice error used by the chart. -/
theorem sampled (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < A)
    (hr : Cone.Range 3 R γ η 0) (he : 4*R^(-(1/8:ℝ)) ≤ γ*η)
    (l : Fin n → Fin 2) (X : Config 2 n) (e : Equiv.Perm (Fin n))
    (hs : ∀ i k : Fin n, i < k → γ*η ≤ X (e k) t - X (e i) t)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hnm : (n:ℝ) ≤ 2*N)
    (hn : 2000 ≤ N) (hR : exp (N^200) ≤ R)
    (hprice : w * Cone.leg A γ η 0 ^ n ≤ exp (C*N^17)) :
    Seam.Sampled N R (fun i : Fin n × Fin 3 => X i.1 i.2)
      (Seam.samples ν R w l) (P.table l e w) C n (magneticUnit ν R) := by
  have h₁ : 1 ≤ R := (Real.one_le_exp_iff.mpr (by positivity)).trans hR
  refine ⟨magneticUnit_nonneg ν hr.hR.le,hnm,?_,P.table_holo _ _ _,?_,?_⟩
  · exact (Cone.magneticUnit_le hν h₁).trans
      ((Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (3/2:ℝ) ≤ 2)).trans_eq
        (Real.rpow_two _))
  · exact fun _ hz => (P.table_bound hν ha hr he l X e hs hw hn hR hz).trans hprice
  · exact fun _ hp => P.table_grid hν hr he l X e hs hw hw' hn hR hp

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
