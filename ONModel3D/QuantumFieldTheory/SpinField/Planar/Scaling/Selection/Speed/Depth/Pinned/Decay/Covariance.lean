module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Decay.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A plane between two translates of a reading splits their covariance.
At separation q times the size of the reading it is at most of order
q to the power -2-2ε, uniformly in the size. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Slab
open scoped InnerProductSpace
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {B r : ℕ} {X P Q : C(Ω,ℝ)} {t : Fin 3}

/-- Covariance with the translate by a, for a centred reading. -/
@[expose] noncomputable def overlapOf (ν : ProbabilityMeasure Ω) (X : C(Ω,ℝ)) (a : Site) : ℝ :=
  ∫ σ, X σ * X (move a σ) ∂ν.toMeasure

private theorem pairing_cauchy (hν : IsFreeBoundaryState betaChi ν) (hP : Half t P) (hQ : Half t Q) :
    0 ≤ pairing ν t P P ∧ 0 ≤ pairing ν t Q Q ∧ pairing ν t P Q ^ 2 ≤ pairing ν t P P * pairing ν t Q Q := by
  let L := Lattice.layer hν t
  obtain ⟨x,hx⟩ := exists_represents L hP
  obtain ⟨y,hy⟩ := exists_represents L hQ
  have h₁ : pairing ν t P P = ‖x‖^2 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) x
    rwa [hx.inner hx] at h
  have h₂ : pairing ν t Q Q = ‖y‖^2 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) y
    rwa [hy.inner hy] at h
  have h₃ : |pairing ν t P Q| ≤ ‖x‖ * ‖y‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) x y
    rwa [hx.inner hy,Complex.norm_real,Real.norm_eq_abs] at h
  rw [h₁,h₂,← mul_pow]
  exact ⟨sq_nonneg _,sq_nonneg _,(sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h₃ 2)⟩

private theorem stationary (hν : IsFreeBoundaryState betaChi ν) (a : Site) (Z : C(Ω,ℝ)) :
    (∫ σ, Z (move a σ) ∂ν.toMeasure) = ∫ σ, Z σ ∂ν.toMeasure := by
  have hp := (Threshold.state_of_free hν).stationary a
  have h := integral_map hp.aemeasurable Z.continuous.aestronglyMeasurable (μ := ν.toMeasure)
  rw [hp.map_eq] at h
  exact h.symm

theorem overlapOf_neg (hν : IsFreeBoundaryState betaChi ν) (X : C(Ω,ℝ)) (a : Site) :
    overlapOf ν X (-a) = overlapOf ν X a := by
  refine Eq.trans (stationary hν a (X * X.comp (move (-a)))).symm ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change X (move a σ) * X (move (-a) (move a σ)) = X σ * X (move a σ)
  have he : move (-a) (move a σ) = σ := by
    funext x
    exact congrArg σ (by abel)
  rw [he,mul_comm]

/-- Two half pairings bound the covariance. -/
private theorem split (hν : IsFreeBoundaryState betaChi ν) (hX : DependsOn X (box r : Set Site)) {a : Site} {q h : ℕ}
    (ha : a t = q) (hr : r ≤ h) (hq : h+r ≤ q) :
    0 ≤ reflected ν X t (1*(2*h)) ∧ 0 ≤ reflected ν X t (-1*(2*(q-h : ℕ))) ∧
      overlapOf ν X a ^ 2 ≤ reflected ν X t (1*(2*h)) * reflected ν X t (-1*(2*(q-h : ℕ))) := by
  classical
  let u : Site := along t (-(h:ℤ))
  let v : Site := a + u
  let P : C(Ω,ℝ) := (X.comp (move u)).comp (turn t)
  let Q : C(Ω,ℝ) := X.comp (move v)
  have hb {x : Site} (hx : x ∈ box r) := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hx t
  have ht (x : Site) : axisReflection t 0 x t = -x t := by simp [axisReflection]
  have hP : Half t P := by
    refine ⟨(box r).image fun x => axisReflection t 0 (u+x),fun y hy => ?_,fun σ τ he => hX fun x hx =>
      he _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun x => axisReflection t 0 (u+x)) hx))⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have := hb hx
    rw [ht,Pi.add_apply]
    simp only [u,along_time]
    omega
  have hQ : Half t Q := by
    refine ⟨(box r).image fun x => v+x,fun y hy => ?_,fun σ τ he => hX fun x hx =>
      he _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun x => v+x) hx))⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have := hb hx
    simp only [v,u,Pi.add_apply,along_time,ha]
    omega
  have hturn (σ : Ω) : turn t (turn t σ) = σ := by
    funext x
    change σ (axisReflection t 0 (axisReflection t 0 x)) = σ x
    refine congrArg σ (funext fun i => ?_)
    by_cases hi : i = t <;> simp [axisReflection,hi]
  have e₁ : pairing ν t P Q = overlapOf ν X a := by
    refine Eq.trans ?_ (stationary hν u (X * X.comp (move a)))
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change X (move u (turn t (turn t σ))) * X (move v σ) = X (move u σ) * X (move a (move u σ))
    rw [hturn]
    refine congrArg (X (move u σ) * X ·) (funext fun x => ?_)
    exact congrArg σ (by simp only [v]; abel)
  have e₂ : pairing ν t P P = reflected ν X t (1*(2*h)) := by
    have hh := stationary hν u (X * X.comp ⟨fun σ => σ ∘ axisReflection t (1*(2*h)),continuous_pi fun _ => continuous_apply _⟩)
    refine Eq.trans ?_ hh
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change X (move u (turn t (turn t σ))) * X (move u (turn t σ)) = X (move u σ) * X (move u σ ∘ axisReflection t (1*(2*h)))
    rw [hturn]
    refine congrArg (X (move u σ) * X ·) (funext fun x => ?_)
    change σ (axisReflection t 0 (u+x)) = σ (u + axisReflection t (1*(2*h)) x)
    refine congrArg σ (funext fun i => ?_)
    by_cases hi : i = t
    · subst hi
      simp only [u,along,axisReflection,Function.update_self,Pi.add_apply,Pi.single_eq_same]
      ring
    · simp [u,along,axisReflection,hi]
  have e₃ : pairing ν t Q Q = reflected ν X t (-1*(2*(q-h : ℕ))) := by
    have hh := stationary hν v (X * X.comp ⟨fun σ => σ ∘ axisReflection t (-1*(2*(q-h : ℕ))),
      continuous_pi fun _ => continuous_apply _⟩)
    refine Eq.trans ?_ hh
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change X (move v (turn t σ)) * X (move v σ) = X (move v σ) * X (move v σ ∘ axisReflection t (-1*(2*(q-h : ℕ))))
    rw [mul_comm]
    refine congrArg (X (move v σ) * X ·) (funext fun x => ?_)
    change σ (axisReflection t 0 (v+x)) = σ (v + axisReflection t (-1*(2*(q-h : ℕ))) x)
    refine congrArg σ (funext fun i => ?_)
    by_cases hi : i = t
    · subst hi
      have : ((q-h : ℕ):ℤ) = q-h := by omega
      simp only [v,u,along,axisReflection,Function.update_self,Pi.add_apply,Pi.single_eq_same,ha,this]
      ring
    · simp [axisReflection,hi]
  have key := pairing_cauchy hν hP hQ
  rwa [e₁,e₂,e₃] at key

/-- The covariance at a shift with one large coordinate. -/
theorem overlap_decay (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) :
    ∃ (ε C : ℝ) (k : ℕ), 0 < ε ∧ 0 ≤ C ∧ 1 ≤ k ∧ ∀ᶠ r : ℕ in atTop, ∀ X : C(Ω,ℝ), Regular ν B r X →
      ∀ (a : Site) (j : Fin 3) (h : ℕ), k*r ≤ h → 2*(h:ℤ) ≤ |a j| →
        |overlapOf ν X a| ≤ C * (((r:ℝ)/h)^(1+ε))^2 := by
  obtain ⟨ε,C,k,hε,hC,hk,hd⟩ := reflected_decay hν hB
  refine ⟨ε,C,k,hε,hC,hk,?_⟩
  filter_upwards [hd,eventually_ge_atTop 1] with r hr hr₁ X hX a j h hh ha
  have hrh : r ≤ h := (Nat.le_mul_of_pos_left r hk).trans hh
  have hh₀ : (0:ℝ) < h := Nat.cast_pos.mpr (by omega)
  have key (b : Site) (hb : b j = (|a j|).toNat) : |overlapOf ν X b| ≤ C * (((r:ℝ)/h)^(1+ε))^2 := by
    let q := (|a j|).toNat
    have hq : 2*h ≤ q := by omega
    obtain ⟨p₁,p₂,h₁⟩ := split hν hX.reads hb hrh (show h+r ≤ q by omega)
    have h₂ := hr X hX j 1 (.inl rfl) h hh
    have h₃ := hr X hX j (-1) (.inr rfl) (q-h) (hh.trans (by omega))
    have h₄ : C * (((r:ℝ)/(q-h : ℕ))^(1+ε))^2 ≤ C * (((r:ℝ)/h)^(1+ε))^2 := by
      have : (h:ℝ) ≤ ((q-h : ℕ):ℝ) := by exact_mod_cast (show h ≤ q-h by omega)
      gcongr
    have h₅ : 0 ≤ C * (((r:ℝ)/h)^(1+ε))^2 := by positivity
    refine abs_le_of_sq_le_sq (h₁.trans ((mul_le_mul h₂ (h₃.trans h₄) p₂ h₅).trans_eq (sq _).symm)) h₅
  rcases le_total 0 (a j) with h₀ | h₀
  · exact key a (by rw [abs_of_nonneg h₀]; omega)
  · rw [← overlapOf_neg hν]
    exact key (-a) (by rw [abs_of_nonpos h₀,Pi.neg_apply]; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
