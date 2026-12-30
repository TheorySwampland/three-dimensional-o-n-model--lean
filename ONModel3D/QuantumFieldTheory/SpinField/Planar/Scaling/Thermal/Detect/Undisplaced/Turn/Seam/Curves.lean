module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Curves
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Point.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Seam.Quarter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Cone.Word

/-! Two holomorphic curves joining the ends of a rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Angular

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Angular

section

variable {β : ℝ}

open NonGaussian (betaChi)
open QFTInfra.Foundation
open Real (exp)
open Grid (Law)

namespace Frame
open Stress.Fixed.Construction.Mesh.Rotation.Angular.Frame

variable {ν : Grid.Law} {R A N γ η w C : ℝ} {t j : Fin 3} {n : ℕ} (P : Frame ν R A t j)

theorem table_grid (hν : Row β ν)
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
  have hb := (Frame.lattice_error P) hν hr l v e (by positivity : 0 < R * R^(-(1/8:ℝ))) hgap
  rw [neg_mul] at hb
  rw [table, Seam.samples, Complex.ofReal_mul w, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hw]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans hb

/-- Sampling the ordered magnetic word at every complex coordinate
near the real table gives the uniform lattice error used by the chart. -/
theorem sampled (hν : Row β ν) (ha : 0 < A)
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
  · exact fun _ hz => ((Frame.table_bound P) hν ha hr he l X e hs hw hn hR hz).trans hprice
  · exact fun _ hp => (Frame.table_grid P) hν hr he l X e hs hw hw' hn hR hp

end Frame

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Angular
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation

section

variable {β : ℝ}

open QFTInfra.Foundation Filter
open Real (exp)
open NonGaussian (betaChi)
open Grid (Law)
open Angular

variable {ν : Grid.Law} {R N A : ℝ} {t j : Fin 3} {n : ℕ}

/-- A fixed permutation works on the whole shear disk. On the real
segment we use the lattice sampling bound at the displaced table. -/
theorem Angular.Frame.curve (P : Frame ν R A t j) (hν : Row β ν)
    (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N)
    (hnm : (n:ℝ) ≤ 2*N) (l : Fin n → Fin 2)
    (X : ℝ → Config 2 n) (Z : ℂ → Fin n → Position) (e : Equiv.Perm (Fin n))
    (hholo : ∀ i, Differentiable ℂ (fun z => Z z i))
    (hreal : ∀ a : ℝ, ∀ i k, Z a i k = (X a i k:ℂ))
    (hgap : Angular.Directed N t j Z e) :
    Shear.Curve N 1000 (fun a => pointMoment ν R l (X a)) := by
  obtain ⟨h₁,h₂,h₃⟩ := Seam.curve_range hn hr
  have hp := leg_curve hn hA ha hnm
  have hcost : Seam.SampleReady 1000 N R := ⟨hn,by linarith only [hn],hr⟩
  refine ⟨fun z => P.sample l (Z z) 0 (List.ofFn e), ?_, ?_, ?_⟩
  · exact (P.analytic l (x := Z) (z := fun _ => 0)
      (fun i k => differentiable_pi.mp (hholo i) k) (differentiable_const 0)
        (List.ofFn e)).differentiableOn
  · intro z hz
    have hz' : ‖z‖ < 4 := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    refine ((Angular.Frame.sample_norm P) hν hA h₃ l (Z z) e ?_).trans ?_
    · intro i k hi
      exact Seam.cone_of_gap (T := Z z (e k)-Z z (e i)) P.first.symm P.second.symm
        (by linarith only [h₂, Real.exp_pos (-(2*N^6))]) (hgap z hz' i k hi)
    · rw [Complex.zero_im]
      exact hp
  intro a ha'
  have hz : ‖(a:ℂ)‖ < 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg ha'.1]
    linarith only [ha'.2]
  have hs (i k : Fin n) (hi : i < k) :
      (Shear.gamma N/2)*(exp (-(2*N^6))/2) ≤ X a (e k) t - X a (e i) t := by
    have he := (hgap a hz i k hi).1
    rw [Pi.sub_apply,hreal,hreal,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re] at he
    exact h₂.trans he

  have ht := Angular.Frame.sampled (w := 1) (C := 1000) P hν hA h₃ h₁ l (X a) e hs zero_le_one le_rfl hnm hn hr
    (by rwa [one_mul])
  have hq := Seam.Sampled.moment (x := X a) ht hcost
  simp only [Angular.Frame.table,Complex.ofReal_one,one_mul] at hq
  change ‖P.sample l (Z a) 0 (List.ofFn e) - (pointMoment ν R l (X a):ℂ)‖ ≤ _
  rw [show Z a = fun i k => (X a i k:ℂ) from funext fun i => funext (hreal a i)]
  refine hq.trans (Real.exp_le_exp.mpr ?_)
  linarith only [pow_le_pow_right₀ hcost.npos (by decide : 8 ≤ 9)]

theorem Shear.curves (A : ℝ) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, exp (N^200) ≤ R →
      ∀ (β : ℝ) (ν : Grid.Law), Row β ν → Frames ν R A →
      ∀ m : ℕ, (m:ℝ) ≤ 2*N → Shear.Curves ν R N m 1000 := by
  filter_upwards [eventually_ge_atTop (2000:ℝ), eventually_ge_atTop A] with N hn ha
  intro R hr β ν hν frames m hm k hk t j h θ l x hx hθ
  have hnm : (k:ℝ) ≤ 2*N := le_trans (Nat.cast_le.mpr hk.le) hm
  have hu : (N^4)⁻¹ ≤ 1/4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by linarith only [hn] : 4 ≤ N) (le_self_pow₀ (by linarith only [hn]) (by decide)))
  refine ⟨(N^4)⁻¹,le_rfl,hu,?_,?_⟩
  · exact (Angular.Frame.curve (frames t j h)) hν hn hr hA ha hnm l
      (fun a => Shear.slide t j ((N^4)⁻¹*a) ∘ x)
      (initial N t j x) _ (initial_holo N t j x) (initial_real N t j x)
      (initial_directed h hn hx)
  · exact (Angular.Frame.curve (frames t j h)) hν hn hr hA ha hnm l
      (fun a => Shear.rotate h θ (Shear.slide t j ((N^4)⁻¹*a) ∘ x))
      (rotated N h θ x) _ (rotated_holo N h θ x) (rotated_real N h θ x)
      (rotated_directed h hn hx hθ)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation
end
