module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Price

/-! # Analytic shear curves from the ordered lattice word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open QFTInfra.Foundation Filter
open Real (exp)
open NonGaussian (betaChi)
open Grid (Law)
open Angular

variable {ν : Law} {R N A : ℝ} {t j : Fin 3} {n : ℕ}

/-- A fixed permutation works on the whole shear disk. On the real
segment we use the lattice sampling bound at the displaced table. -/
theorem Angular.Frame.curve (P : Frame ν R A t j) (hν : IsFreeBoundaryState betaChi ν)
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
    refine (P.sample_norm hν hA h₃ l (Z z) e ?_).trans ?_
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

  have ht := P.sampled hν hA h₃ h₁ l (X a) e hs (w := 1) zero_le_one le_rfl hnm hn hr
    (C := 1000) (by rwa [one_mul])
  have hq := Seam.Sampled.moment (x := X a) ht hcost
  simp only [Angular.Frame.table,Complex.ofReal_one,one_mul] at hq
  change ‖P.sample l (Z a) 0 (List.ofFn e) - (pointMoment ν R l (X a):ℂ)‖ ≤ _
  rw [show Z a = fun i k => (X a i k:ℂ) from funext fun i => funext (hreal a i)]
  refine hq.trans (Real.exp_le_exp.mpr ?_)
  linarith only [pow_le_pow_right₀ hcost.npos (by decide : 8 ≤ 9)]

theorem Shear.curves (A : ℝ) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, exp (N^200) ≤ R →
      ∀ ν : Law, IsFreeBoundaryState betaChi ν → Frames ν R A →
      ∀ m : ℕ, (m:ℝ) ≤ 2*N → Shear.Curves ν R N m 1000 := by
  filter_upwards [eventually_ge_atTop (2000:ℝ), eventually_ge_atTop A] with N hn ha
  intro R hr ν hν frames m hm k hk t j h θ l x hx hθ
  have hnm : (k:ℝ) ≤ 2*N := le_trans (Nat.cast_le.mpr hk.le) hm
  have hu : (N^4)⁻¹ ≤ 1/4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by linarith only [hn] : 4 ≤ N) (le_self_pow₀ (by linarith only [hn]) (by decide)))
  refine ⟨(N^4)⁻¹,le_rfl,hu,?_,?_⟩
  · exact (frames t j h).curve hν hn hr hA ha hnm l
      (fun a => Shear.slide t j ((N^4)⁻¹*a) ∘ x)
      (initial N t j x) _ (initial_holo N t j x) (initial_real N t j x)
      (initial_directed h hn hx)
  · exact (frames t j h).curve hν hn hr hA ha hnm l
      (fun a => Shear.rotate h θ (Shear.slide t j ((N^4)⁻¹*a) ∘ x))
      (rotated N h θ x) _ (rotated_holo N h θ x) (rotated_real N h θ x)
      (rotated_directed h hn hx hθ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
