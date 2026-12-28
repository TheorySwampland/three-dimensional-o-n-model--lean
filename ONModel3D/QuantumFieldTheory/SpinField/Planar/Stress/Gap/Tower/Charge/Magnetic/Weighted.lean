module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Derivative.Atom

/-! Transferring a compactly weighted integral across the reflecting plane.
The differentiated cutoff is supported away from the distinguished point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace Fixed.Gap

open NonGaussian Scaling QFTInfra.CFT
open Critical.Interaction hiding radius
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open WardFlux.Single (Killing localAction)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
  {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
  {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
  {m k : ℕ} {x p : Point 2} {y : Config 2 m} {l : Fin m → ι}
  {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r ρ Δ : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)}

namespace Tower.Charge.Magnetic

open Mirror

variable {w : Word ι ρ} {F J : Word ι ρ → ℝ}
  {N : ℕ} {ε : ℝ} {c : Fin N → ℝ} {u : Fin N → Word (Fin 2) ρ}

open Fixed.Construction.Response (integrable_weight)

variable {a : ι} {P : Positive σ τ ρ} {b : Point 2 → ℝ}

def room (P : Positive σ τ ρ) (x : Point 2) : Prop :=
  ρ < x 0 ∧ x ∉ Set.range P.point

theorem separated (P : Positive σ τ ρ) (w : Word ι ρ) :
    Function.Injective (Fin.append P.point w.point) :=
  Fin.append_injective_iff.mpr ⟨P.distinct, w.distinct,
    fun i j h => (lt_trans (w.below j) (P.above i)).ne
      (congrArg (fun p : Point 2 => p 0) h.symm)⟩

theorem room.inj (hx : room P x) (w : Word ι ρ) :
    Function.Injective (Fin.cons x (Fin.append P.point w.point)) := by
  refine Fin.cons_injective_iff.mpr ⟨?_, separated P w⟩
  rintro ⟨j,hj⟩
  cases j using Fin.addCases with
  | left j =>
    rw [Fin.append_left] at hj
    exact hx.2 ⟨j,hj⟩
  | right j =>
    rw [Fin.append_right] at hj
    exact (lt_trans (w.below j) hx.1).ne (congrArg (fun p : Point 2 => p 0) hj)

theorem reading_continuous (hj : PointSource.Joint ν Y H) (hx : room P x)
    (w : Word ι ρ) : ContinuousAt (fun z => reading H P a z w) x := by
  have hc : Continuous (fun z : Point 2 =>
      (Fin.cons z (Fin.append P.point w.point) : Config 2 (P.length+w.length+1))) :=
    continuous_id.finCons (A := fun _ : Fin (P.length+w.length+1) => Point 2) continuous_const
  exact (hj.analytic (Fin.cons a (Fin.append P.label w.label))
    (hx.inj w)).continuousAt.comp
      (f := fun z => (Fin.cons z (Fin.append P.point w.point) :
        Config 2 (P.length+w.length+1))) hc.continuousAt

def reflectedNorm (H : PointSource.Collection ι) (P : Positive σ τ ρ)
    (a : ι) (x : Point 2) : ℝ :=
  let q : Config 2 (P.length+1) := Fin.cons x P.point
  let L : Fin (P.length+1) → ι := Fin.cons a P.label
  Real.sqrt ((∏ i, parity σ τ (L i)) *
    H ((P.length+1)+(P.length+1)) (Fin.append L L) (Fin.append q (reflect ρ ∘ q)))

theorem reflectedNorm_continuous (hj : PointSource.Joint ν Y H)
    (ha : a ∈ Set.range σ ∨ a ∈ Set.range τ) (hx : room P x) :
    ContinuousAt (reflectedNorm H P a) x := by
  let Q := prepend P ha hx
  let q := fun z => (Fin.cons z P.point : Config 2 (P.length+1))
  let Z (z : Point 2) := Fin.append (q z) (reflect ρ ∘ q z)
  have hq : Continuous q :=
    continuous_id.finCons (A := fun _ : Fin (P.length+1) => Point 2) continuous_const
  have hr : Continuous (reflect ρ) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = 0
    · subst i
      simp only [reflect_zero]
      fun_prop
    simp only [reflect, Function.update_of_ne hi]
    exact continuous_apply i
  have hZ : Continuous Z := by
    refine continuous_pi fun i => ?_
    cases i using Fin.addCases with
    | left j =>
      simp only [Z, Fin.append_left]
      exact (continuous_apply j).comp hq
    | right j =>
      simp only [Z, Fin.append_right, Function.comp_apply]
      exact hr.comp ((continuous_apply j).comp hq)
  let L : Fin (P.length+1) → ι := Fin.cons a P.label
  have hi : Function.Injective (Z x) := separated Q Q.mirror
  have hm := (hj.analytic (Fin.append L L) hi).continuousAt.comp
    (f := Z) hZ.continuousAt
  exact ((continuousAt_const (y := ∏ i, parity σ τ (L i))).mul hm).sqrt

theorem reading_integrable (hj : PointSource.Joint ν Y H) (hb : Continuous b)
    (hc : HasCompactSupport b) (hs : ∀ x ∈ tsupport b, room P x)
    (a : ι) (w : Word ι ρ) :
    Integrable (fun x => b x * reading H P a x w) := by
  simp_rw [mul_comm (b _)]
  exact integrable_weight hb hc (fun x hx => reading_continuous hj (hs x hx) w)

theorem controlled_integral (hj : PointSource.Joint ν Y H) (hb : Continuous b)
    (hc : HasCompactSupport b) (hs : ∀ x ∈ tsupport b, room P x)
    (ha : a ∈ Set.range σ ∨ a ∈ Set.range τ) :
    Controlled H σ τ w (fun z => ∫ x, b x * reading H P a x z) := by
  let A := reflectedNorm H P a
  have hi : Integrable (fun x => A x * |b x|) :=
    integrable_weight hb.abs (hc.comp_left (g := abs) abs_zero)
      (fun x hx => reflectedNorm_continuous hj ha
        (hs x (tsupport_comp_subset (g := abs) abs_zero b hx)))
  refine ⟨∫ x, A x * |b x|, ?_⟩
  intro N ε c u hε ht
  have hm (z) := reading_integrable hj hb hc hs a z
  have hT (i : Fin N) (_ : i ∈ Finset.univ) :=
    (hm ((u i).map σ)).const_mul (c i)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hT, ← integral_sub (hm w) (integrable_finsetSum _ hT)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((hm w).sub (integrable_finsetSum _ hT)).abs (hi.const_mul _) ?_)

  intro x
  dsimp only
  by_cases hx : x ∈ tsupport b
  · have hh : ρ < x 0 ∧ x ∉ Set.range P.point := hs x hx
    have hr := reading_error hε ht (prepend P ha hh)
    have he : B H (prepend P ha hh) = reading H P a x := funext (B_prepend H P ha hh)
    rw [Mirror.error, he] at hr
    simp only [mul_left_comm (c _) (b x), ← Finset.mul_sum, ← mul_sub, abs_mul]
    rw [mul_comm |b x|, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero, abs_zero,
    Finset.sum_const_zero, sub_self, le_refl]

end Tower.Charge.Magnetic

end Fixed.Gap

namespace Fixed.Gap

open NonGaussian Scaling QFTInfra.CFT
open Critical.Interaction hiding radius
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open WardFlux.Single (Killing localAction)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
  {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
  {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
  {m k : ℕ} {x p : Point 2} {y : Config 2 m} {l : Fin m → ι}
  {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r ρ Δ : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)}

namespace Tower.Charge.Magnetic

open Mirror

variable {w : Word ι ρ} {F J : Word ι ρ → ℝ}
  {N : ℕ} {ε : ℝ} {c : Fin N → ℝ} {u : Fin N → Word (Fin 2) ρ}

theorem weight_support (V : Point 2 → Point 2) (g : Point 2 → ℝ) (i j : Fin 3) :
    tsupport (fun z => weight V g z i j / 2) ⊆ tsupport (fderiv ℝ g) := by
  let A := fun (D : Point 2 →L[ℝ] ℝ) => D (axis i)
  have hA : tsupport (fun z => fderiv ℝ g z (axis i)) ⊆ tsupport (fderiv ℝ g) :=
    tsupport_comp_subset (g := A) rfl _
  have he : (fun z => weight V g z i j / 2) =
      fun z => fderiv ℝ g z (axis i) * (V z j / 2) := by
    funext z
    rw [weight,mul_div_assoc]
  rw [he]
  exact tsupport_mul_subset_left.trans hA

theorem weight_continuous (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) (i j : Fin 3) :
    Continuous (fun z => weight V g z i j / 2) :=
  (((hg.continuous_fderiv (by simp)).clm_apply continuous_const).mul
    ((continuous_apply j).comp hV.continuous)).div_const _

theorem weight_compact (V : Point 2 → Point 2) (hc : HasCompactSupport g) (i j : Fin 3) :
    HasCompactSupport (fun z => weight V g z i j / 2) :=
  IsCompact.of_isClosed_subset (hc.fderiv ℝ) (isClosed_tsupport _) (weight_support V g i j)

def observed (H : PointSource.Collection ι) (P : Positive σ τ ρ) (V : Point 2 → Point 2)
    (g : Point 2 → ℝ) (z : Word ι ρ) : ℝ :=
  charge H τ (Fin.append P.label z.label) (Fin.append P.point z.point) V g

theorem controlled_charge (hj : PointSource.Joint ν Y H) (P : Positive σ τ ρ)
    (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : ∀ x ∈ tsupport (fderiv ℝ g), room P x) :
    Controlled H σ τ w (observed H P V g) := by
  let A (i j : Fin 3) := fun z => weight V g z i j / 2
  let F (i j : Fin 3) (z : Word ι ρ) :=
    ∫ x, A i j x * reading H P (τ (i,j)) x z
  have hr (i j : Fin 3) : ∀ x ∈ tsupport (A i j), room P x :=
    fun x hx => hs x (weight_support V g i j hx)
  have hF (i j : Fin 3) : Controlled H σ τ w (F i j) :=
    controlled_integral hj (weight_continuous hV hg i j) (weight_compact V hc i j)
      (hr i j) (Or.inr ⟨(i,j),rfl⟩)
  have he : observed H P V g = fun z => ∑ i, ∑ j, F i j z := by
    funext z
    have hi (i j : Fin 3) := reading_integrable hj (weight_continuous hV hg i j)
      (weight_compact V hc i j) (hr i j) (τ (i,j)) z
    change (∫ x, ∑ i, ∑ j, A i j x * reading H P (τ (i,j)) x z) = _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)
  rw [he]
  exact Controlled.sum fun i => Controlled.sum (hF i)

private theorem charge_cast (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (h : k = m) (l : Fin m → ι) (y : Config 2 m) (V : Point 2 → Point 2) (g : Point 2 → ℝ) :
    charge H τ (l ∘ Fin.cast h) (y ∘ Fin.cast h) V g = charge H τ l y V g := by
  subst k
  rfl

theorem vacant_observed (H : PointSource.Collection ι) (w : Word ι ρ)
    (V : Point 2 → Point 2) (g : Point 2 → ℝ) :
    observed H (vacant σ τ ρ) V g w = charge H τ w.label w.point V g := by
  simp only [observed,vacant,Fin.elim0_append]
  exact charge_cast H τ _ _ _ V g

theorem marked_observed (H : PointSource.Collection ι) {a : ι}
    (ha : a ∈ Set.range σ ∨ a ∈ Set.range τ) (hp : ρ < p 0)
    (w : Word ι ρ) (V : Point 2 → Point 2) (g : Point 2 → ℝ) :
    observed H (atom ha hp) V g w =
      charge H τ (Fin.cons a w.label) (Fin.cons p w.point) V g := by
  simp only [observed,atom,Fin.append_left_eq_cons]
  exact charge_cast H τ _ _ _ V g

end Tower.Charge.Magnetic

end Fixed.Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
