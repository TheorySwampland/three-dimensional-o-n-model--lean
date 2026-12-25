module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Bridge

/-! The contractions across a plane in summable/double.md section 两个小对 cost
one shell energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (scalar_sq_le)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {M : ℕ} {B : ℝ} {n : Normal} {m : ℤ}

theorem green_across (hr : IsReflectionPositiveState ν.toMeasure) {f g : Site →₀ ℝ}
    (h : (Below n m f ∧ Above n m g) ∨ (Above n m f ∧ Below n m g)) :
    |green i ν f g| ≤ Real.sqrt (green i ν f (reflect n m f)) *
      Real.sqrt (green i ν g (reflect n m g)) := by
  have key {f g : Site →₀ ℝ} (h1 : Below n m f) (h2 : Above n m g) :
      green i ν f g ^ 2 ≤ green i ν f (reflect n m f) * green i ν g (reflect n m g) := by
    have := scalar_sq_le hr n (le_refl m) f.support.finite_toSet h1 g.support.finite_toSet h2
      (local_field (ν := ν) i fun x hx => hx) (local_field (ν := ν) i fun x hx => hx)
    simp only [field_reflect] at this
    exact this
  have hf : 0 ≤ green i ν f (reflect n m f) :=
    green_reflect_nonneg hr (h.imp (fun h => h.1) fun h => h.1)
  rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_mul hf]
  refine Real.sqrt_le_sqrt ?_
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact key h1 h2
  · rw [green_comm,mul_comm]
    exact key h2 h1

theorem contract (I : Input β i j ν) (M : ℕ) (hB : 0 < B) : ∃ Q, 0 ≤ Q ∧ ∀ k : ℕ, M + 2 ≤ k →
    ∀ (n : Normal) (m : ℤ) (f g u w : Site →₀ ℝ),
      ((Below n m f ∧ Below n m g ∧ Above n m u ∧ Above n m w) ∨
        (Above n m f ∧ Above n m g ∧ Below n m u ∧ Below n m w)) →
      Starred i j ν n m k M B f → Starred i j ν n m k M B u →
      Inside n m k M B g → Inside n m k M B w →
      |green i ν f u * green i ν g w| + |green i ν f w * green i ν g u| ≤
        Q * 1024^k * shell i j ν (k-M) := by
  obtain ⟨C,hC,hG⟩ := exists_green_bound I.state I.symmetric i
  let A : ℝ := 729 * 2048^M * B^2
  let G : ℝ := B^2 * C * 32^M
  have hA : 0 ≤ A := by positivity
  have hG0 : 0 ≤ G := by positivity
  refine ⟨2*(A*G),by positivity,fun k hk n m f g u w hs sf su hg hw => ?_⟩
  have he : 0 ≤ shell i j ν (k-M) := I.shell_nonneg (by omega)
  have gg := inside_green (i := i) hG hB hg
  have gw := inside_green (i := i) hG hB hw
  have hr := I.reflection
  have pf : 0 ≤ green i ν f (reflect n m f) := green_reflect_nonneg hr
    (hs.imp (fun h => h.1) fun h => h.1)
  have pg : 0 ≤ green i ν g (reflect n m g) := green_reflect_nonneg hr
    (hs.imp (fun h => h.2.1) fun h => h.2.1)
  have pu : 0 ≤ green i ν u (reflect n m u) := green_reflect_nonneg hr
    (hs.symm.imp (fun h => h.2.2.1) fun h => h.2.2.1)
  have pw : 0 ≤ green i ν w (reflect n m w) := green_reflect_nonneg hr
    (hs.symm.imp (fun h => h.2.2.2) fun h => h.2.2.2)
  have c1 := green_across (i := i) hr (f := f) (g := u)
    (hs.imp (fun h => ⟨h.1,h.2.2.1⟩) fun h => ⟨h.1,h.2.2.1⟩)
  have c2 := green_across (i := i) hr (f := g) (g := w)
    (hs.imp (fun h => ⟨h.2.1,h.2.2.2⟩) fun h => ⟨h.2.1,h.2.2.2⟩)
  have c3 := green_across (i := i) hr (f := f) (g := w)
    (hs.imp (fun h => ⟨h.1,h.2.2.2⟩) fun h => ⟨h.1,h.2.2.2⟩)
  have c4 := green_across (i := i) hr (f := g) (g := u)
    (hs.imp (fun h => ⟨h.2.1,h.2.2.1⟩) fun h => ⟨h.2.1,h.2.2.1⟩)
  let E := A * 32^k * shell i j ν (k-M)
  let H := G * 32^k
  have hE : 0 ≤ E := by positivity
  have hH : 0 ≤ H := by positivity
  let a := Real.sqrt (green i ν f (reflect n m f))
  let b := Real.sqrt (green i ν g (reflect n m g))
  let c := Real.sqrt (green i ν u (reflect n m u))
  let d := Real.sqrt (green i ν w (reflect n m w))
  have la : a ≤ Real.sqrt E := Real.sqrt_le_sqrt sf
  have lb : b ≤ Real.sqrt H := Real.sqrt_le_sqrt gg
  have lc : c ≤ Real.sqrt E := Real.sqrt_le_sqrt su
  have ld : d ≤ Real.sqrt H := Real.sqrt_le_sqrt gw
  have qa : 0 ≤ a := Real.sqrt_nonneg _
  have qb : 0 ≤ b := Real.sqrt_nonneg _
  have qc : 0 ≤ c := Real.sqrt_nonneg _
  have qd : 0 ≤ d := Real.sqrt_nonneg _
  have hp : (a*c)*(b*d) ≤ E * H := by
    calc _ ≤ (Real.sqrt E * Real.sqrt E) * (Real.sqrt H * Real.sqrt H) := by gcongr
      _ = _ := by rw [Real.mul_self_sqrt hE,Real.mul_self_sqrt hH]
  have h1 : |green i ν f u * green i ν g w| ≤ E * H := by
    rw [abs_mul]
    exact (mul_le_mul c1 c2 (abs_nonneg _) (mul_nonneg qa qc)).trans hp
  have h2 : |green i ν f w * green i ν g u| ≤ E * H := by
    rw [abs_mul]
    exact (mul_le_mul c3 c4 (abs_nonneg _) (mul_nonneg qa qd)).trans
      (le_trans (le_of_eq (by simp only [a,b,c,d]; ring)) hp)
  have e : (1024:ℝ)^k = 32^k * 32^k := by rw [← mul_pow]; norm_num
  rw [e]
  refine (add_le_add h1 h2).trans_eq ?_
  simp only [E,H]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
