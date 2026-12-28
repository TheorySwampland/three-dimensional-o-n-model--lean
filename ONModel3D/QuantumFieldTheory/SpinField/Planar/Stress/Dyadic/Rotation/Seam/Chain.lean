module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Word

/-! # The ordered magnetic word on a product of coordinate disks -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open NonGaussian (betaChi)
open QFTInfra.Foundation
open Real (exp)
open Grid (Law)

namespace Frame

variable {ν : Law} {R A N γ η w C : ℝ} {t j : Fin 3} {n : ℕ} (P : Frame ν R A t j)

theorem sample_norm (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < A)
    {z : ℂ} (hr : Cone.Range 3 R γ η z) (l : Fin n → Fin 2)
    (X : Fin n → Position) (e : Equiv.Perm (Fin n))
    (hg : ∀ i k : Fin n, i < k →
      Cone.Gap γ η z (X (e k) t-X (e i) t) (X (e k) j-X (e i) j)
        (X (e k) P.third-X (e i) P.third)) :
    ‖P.sample l X z (List.ofFn e)‖ ≤ Cone.leg A γ η z.im ^ n := by
  have hb := P.magnetic.chain_le hν ha P.cut hr l
    (p := List.ofFn e) (t := fun i k => X k t-X i t)
    (x := fun i k => X k j-X i j) (y := fun i k => X k P.third-X i P.third)
    (List.pairwise_ofFn.mpr (fun i k hik => hg i k hik))
  rw [List.length_ofFn] at hb
  exact hb

def table (l : Fin n → Fin 2) (e : Equiv.Perm (Fin n)) (w : ℝ)
    (z : Fin n × Fin 3 → ℂ) : ℂ :=
  (w:ℂ) * P.sample l (fun i k => z (i,k)) 0 (List.ofFn e)

theorem table_holo (l : Fin n → Fin 2) (e : Equiv.Perm (Fin n)) (w : ℝ) :
    Differentiable ℂ (P.table l e w) :=
  (P.analytic l (x := fun z : Fin n × Fin 3 → ℂ => fun i k => z (i,k))
    (z := fun _ => 0) (fun i k => differentiable_apply (i,k))
    (differentiable_const 0) (List.ofFn e)).const_mul _

theorem table_bound (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < A)
    (hr : Cone.Range 3 R γ η 0) (he : 4*R^(-(1/8:ℝ)) ≤ γ*η)
    (l : Fin n → Fin 2) (X : Config 2 n) (e : Equiv.Perm (Fin n))
    (hs : ∀ i k : Fin n, i < k → γ*η ≤ X (e k) t - X (e i) t)
    (hw : 0 ≤ w) (hn : 2000 ≤ N) (hR : exp (N^200) ≤ R)
    {z : Fin n × Fin 3 → ℂ} (hz : ∀ i, ‖z i - (X i.1 i.2:ℂ)‖ ≤ R^(-(1/5:ℝ))) :
    ‖P.table l e w z‖ ≤ w * Cone.leg A γ η 0 ^ n := by
  rw [table, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  refine mul_le_mul_of_nonneg_left ?_ hw
  have hq := P.sample_norm hν ha hr l (fun i k => z (i,k)) e
    (fun i k hi => Seam.disk_gap hn hR he (X := fun a => z (e i,a))
      (Y := fun a => z (e k,a)) (x := X (e i)) (y := X (e k)) j P.third
      (hs i k hi) (fun a => hz (e i,a)) (fun a => hz (e k,a)))
  rw [Complex.zero_im] at hq
  exact hq

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
