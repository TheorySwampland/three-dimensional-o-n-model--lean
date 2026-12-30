module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Polynomial

/-! Substitution of an analytic scalar only depends on the selected
finite jets of the table. This includes substitutions modulo a
weighted relation, for example after multiplication by a velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ

open MvPowerSeries IsLocalRing Filter
open Network.Flow (analytic_apply)
open scoped Topology

variable {ι Ω X R : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [CommRing R] [Algebra ℝ R] {N : ℕ} {φ : MvPowerSeries ι ℝ →ₐ[ℝ] R}
    {u v : (ι → ℝ) → X} {C : Ω → X →L[ℝ] ℝ} {r : R} {o : X}
    {L : (ι → ℝ) → X →L[ℝ] ℝ}
    {f : X → ℝ}

open UniqueCFT.Rigidity.Arc.QuotientRing (maximal_series)

omit [CompleteSpace X] in
private theorem expand_at {H : X → X →L[ℝ] ℝ} (hH : AnalyticAt ℝ H o)
    (hf : f =ᶠ[𝓝 o] fun y => f o + H y (y-o))
    (hu : AnalyticAt ℝ u 0) (hu₀ : u 0 = o) :
    formal (f ∘ u) = formal (fun _ => f o) + formal (fun x => H (u x) (u x - o)) := by
  have he : f ∘ u =ᶠ[𝓝 0] fun x => f o + H (u x) (u x-o) :=
    (hu.continuousAt.tendsto.mono_right (le_of_eq (congrArg nhds hu₀))).eventually hf
  exact (congr he).trans (formal_add analyticAt_const (analytic_apply (hH.comp_of_eq hu hu₀)
    (hu.sub analyticAt_const)))

set_option maxHeartbeats 480000 in
theorem congr_weighted (hC : ∀ x, (∀ c, C c x = 0) → x = 0)
    (hφ : maximalIdeal (MvPowerSeries ι ℝ)^(N+1) ≤ RingHom.ker φ.toRingHom)
    (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0) (hu₀ : u 0 = o) (hv₀ : v 0 = o)
    (h : ∀ c, φ (formal (C c ∘ u)) * r = φ (formal (C c ∘ v)) * r)
    (hf : AnalyticAt ℝ f o) :
    φ (formal (f ∘ u)) * r = φ (formal (f ∘ v)) * r := by
  suffices ∀ n : ℕ, (∀ q ∈ maximalIdeal (MvPowerSeries ι ℝ)^n, φ q * r = 0) →
      φ (formal (f ∘ u)) * r = φ (formal (f ∘ v)) * r by
    refine this (N+1) fun q hq => ?_
    rw [show φ q = 0 from hφ hq,zero_mul]
  intro n hn
  induction n generalizing f r with
  | zero =>
    have hr : r = 0 := by simpa using hn 1 (by simp)
    rw [hr,mul_zero,mul_zero]
  | succ n ih =>
    obtain ⟨H,hH,he,_⟩ := Direction.difference hf
    have ha := hH.comp_of_eq hu hu₀
    have hb := hH.comp_of_eq hv hv₀
    rw [expand_at hH he hu hu₀,expand_at hH he hv hv₀,map_add,map_add,add_mul,add_mul]
    apply congrArg (φ (formal (fun _ => f o)) * r + ·)
    refine (moving_shift hC hφ hu hv h ha o).trans ?_
    obtain ⟨D,hD,hd⟩ := split_centered hv hv₀
    change φ (formal (fun x => (H ∘ u) x (v x - o))) * r =
      φ (formal (fun x => (H ∘ v) x (v x - o))) * r
    rw [hd _ ha,hd _ hb,map_sum,map_sum,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    let p := formal (fun x : ι → ℝ => x i)
    have hp : p ∈ maximalIdeal (MvPowerSeries ι ℝ) :=
      maximal_series.mpr ((constant _).trans rfl)
    have hn' (q) (hq : q ∈ maximalIdeal (MvPowerSeries ι ℝ)^n) :
        φ q * (φ p * r) = 0 := by
      rw [← mul_assoc,← map_mul]
      apply hn
      rw [pow_succ]
      exact Ideal.mul_mem_mul hq hp
    have h' (c) : φ (formal (C c ∘ u)) * (φ p * r) = φ (formal (C c ∘ v)) * (φ p * r) := by
      rw [mul_left_comm,h,mul_left_comm]
    have he' (a : X) : φ (formal (fun x => H (u x) a)) * (φ p * r) =
        φ (formal (fun x => H (v x) a)) * (φ p * r) :=
      ih (r := φ p * r) (f := fun y => H y a) h'
        (analytic_apply hH analyticAt_const) hn'
    rw [map_mul,map_mul,mul_assoc,mul_assoc,mul_left_comm (φ p),mul_left_comm (φ p)]
    exact moving_apply (L := H ∘ u) (G := H ∘ v) (u := D i) (r := φ p * r) hφ ha hb he' (hD i)

theorem congr_analytic (hC : ∀ x, (∀ c, C c x = 0) → x = 0)
    (hφ : maximalIdeal (MvPowerSeries ι ℝ)^(N+1) ≤ RingHom.ker φ.toRingHom)
    (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0) (hu₀ : u 0 = o) (hv₀ : v 0 = o)
    (h : ∀ c, φ (formal (C c ∘ u)) = φ (formal (C c ∘ v)))
    (hf : AnalyticAt ℝ f o) : φ (formal (f ∘ u)) = φ (formal (f ∘ v)) := by
  simpa only [mul_one] using congr_weighted (r := (1 : R)) hC hφ hu hv hu₀ hv₀
    (fun c => congrArg (· * 1) (h c)) hf

theorem sample_comp {F : ι → MvPowerSeries ι ℝ} {M : ℕ}
    (hC : ∀ x, (∀ c, C c x = 0) → x = 0)
    (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0) (hu₀ : u 0 = o) (hv₀ : v 0 = o)
    (h : ∀ c, sample F M (C c ∘ u) = sample F M (C c ∘ v))
    (hf : AnalyticAt ℝ f o) :
    sample F M (f ∘ u) = sample F M (f ∘ v) := by
  apply Separated.ext
  intro n hn ψ
  apply Subtype.ext
  have he (c) : specialize ψ (formal (C c ∘ u)) = specialize ψ (formal (C c ∘ v)) :=
    congrArg (Separated.along hn ψ) (h c)
  exact congr_analytic (φ := specialize ψ) hC (specialize_tail ψ) hu hv hu₀ hv₀ he hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ
end
