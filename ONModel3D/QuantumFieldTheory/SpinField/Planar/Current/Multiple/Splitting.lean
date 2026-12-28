module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Kernel

/-!
# Splitting all currents at once

The kernel written with ordered determinants agrees with the indexed one
whenever the ends are distinct. Uniform convergence with moving
directions then gives the simultaneous splitting with all derivatives.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function Filter
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {B : ℝ} {m n : ℕ}

/-- The order of the arguments in the determinant expansion. -/
private def order (m n : ℕ) : Fin (m + (m + n)) ≃ (Fin m × Bool) ⊕ Fin n :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)).trans
    { toFun := Sum.elim (fun i => Sum.inl (i, false)) (Sum.elim (fun i => Sum.inl (i, true)) Sum.inr)
      invFun := Sum.elim (fun p => if p.2 then Sum.inr (Sum.inl p.1) else Sum.inl p.1)
        fun s => Sum.inr (Sum.inr s)
      left_inv := by rintro (i | i | s) <;> simp
      right_inv := by
        rintro (⟨i, b⟩ | s)
        · cases b <;> simp
        · rfl }

private theorem order_append {α : Type} (f : (Fin m × Bool) ⊕ Fin n → α) :
    f ∘ order m n = Fin.append (fun i => f (Sum.inl (i, false)))
      (Fin.append (fun i => f (Sum.inl (i, true))) fun s => f (Sum.inr s)) := by
  funext k
  cases k using Fin.addCases with
  | left i => simp [order]
  | right k => cases k using Fin.addCases <;> simp [order]

theorem pair_packed (hp : Permutes K) (Δ B : ℝ) (v : Fin m → Point 2) (h : Fin m → Spacing)
    (l : Fin n → Fin 2) (x : Config 2 (m + n))
    (hi : Injective (ends v (fun i => (h i).val) (x ∘ finSumFinEquiv))) :
    spinPairKernel K Δ B v h l x =
      packed K Δ B v (fun i => (h i).val) l (x ∘ finSumFinEquiv) := by
  unfold spinPairKernel packed
  dsimp only
  refine congrArg₂ (fun a b : ℝ => a * b) rfl (Finset.sum_congr rfl fun s _ => ?_)
  have hs (i : Fin m) : orientation (if s i then 0 else 1) (if s i then 1 else 0) = sign (s i) := by
    cases s i <;> simp [orientation, sign]
  simp only [hs]
  congr 1
  refine Eq.trans ?_ (word_eq hp (l := labels s l) hi (order m n)).symm
  refine congrArg₂ (fun (a : Fin (m + (m + n)) → Fin 2) (b : Config 2 (m + (m + n))) =>
    K (m + (m + n)) a b) ?_ ?_
  · refine Eq.trans ?_ (order_append (labels s l)).symm
    congr 1
    · funext i
      cases hsi : s i <;> simp [labels, color, hsi]
    · congr 1
      funext i
      cases hsi : s i <;> simp [labels, color, hsi]
  · refine Eq.trans ?_ (order_append (ends v (fun i => (h i).val) (x ∘ finSumFinEquiv))).symm
    have h₁ : (fun i => x (Fin.castAdd n i) - (h i).val • v i) = fun i =>
        ends v (fun i => (h i).val) (x ∘ finSumFinEquiv) (Sum.inl (i, false)) := by
      funext i
      simp [ends, sign, sub_eq_add_neg]
    have h₂ : (fun i => x (Fin.castAdd n i) + (h i).val • v i) = fun i =>
        ends v (fun i => (h i).val) (x ∘ finSumFinEquiv) (Sum.inl (i, true)) := by
      funext i
      simp [ends, sign]
    have h₃ : (fun i => x (Fin.natAdd m i)) = fun i =>
        ends v (fun i => (h i).val) (x ∘ finSumFinEquiv) (Sum.inr i) := by
      funext i
      simp [ends]
    rw [h₁, h₂, h₃]

/-- Smoothness holds as long as all ends are distinct. -/
theorem packed_contDiffAt {C S : Type} [Fintype C] [Fintype S] [DecidableEq C]
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (B : ℝ) {v : C → Point 2} {w : C → ℝ}
    (l : S → Fin 2) {y : C ⊕ S → Point 2} (he : Injective (ends v w y)) :
    ContDiffAt ℝ ∞ (packed K Δ B v w l) y := by
  have hc : ContDiff ℝ ∞ fun y : C ⊕ S → Point 2 => ends v w y := by
    refine contDiff_pi.mpr ?_
    rintro (⟨c, b⟩ | s)
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ⊕ S => Point 2)
        (Sum.inl c)).contDiff.add contDiff_const
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ⊕ S => Point 2)
        (Sum.inr s)).contDiff
  refine contDiffAt_const.mul (ContDiffAt.sum fun s _ => ?_)
  exact contDiffAt_const.mul ((word_analytic h (labels s l) he).contDiffAt.comp y hc.contDiffAt)

private theorem ends_open {C S : Type} [Fintype C] [Fintype S] (v : C → Point 2) (w : C → ℝ) :
    IsOpen {y : C ⊕ S → Point 2 | Injective (ends v w y)} := by
  classical
  have hc : Continuous fun y : C ⊕ S → Point 2 => ends v w y := by
    refine continuous_pi ?_
    rintro (⟨c, b⟩ | s)
    · exact (continuous_apply (Sum.inl c)).add continuous_const
    · exact continuous_apply (Sum.inr s)
  exact (open_injective (C := C × Bool) (S := S)).preimage hc

/-- List the positions as currents followed by spins. -/
private def split (m n : ℕ) : Config 2 (m + n) →L[ℝ] (Fin m ⊕ Fin n → Point 2) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (finSumFinEquiv k)

private def directions (I : List (Fin (m + n) × Fin 3)) : List (Fin m ⊕ Fin n → Point 2) :=
  (I.map fun p => (Pi.single p.1 (Pi.single p.2 1) : Config 2 (m + n))).map (split m n)

private theorem partial_split (I : List (Fin (m + n) × Fin 3)) {f : Config 2 (m + n) → ℝ}
    {g : (Fin m ⊕ Fin n → Point 2) → ℝ} {U : Set (Fin m ⊕ Fin n → Point 2)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (he : ∀ x, split m n x ∈ U → f x = g (split m n x))
    {x : Config 2 (m + n)} (hx : split m n x ∈ U) :
    partialDerivatives I f x = along (directions I) g (split m n x) := by
  rw [partial_eq_along]
  have ho : IsOpen {x | split m n x ∈ U} := hU.preimage (split m n).continuous
  have h₁ := along_congr ho (f := f) (g := fun x => g (split m n x + 0))
    (fun x hx => by simpa using he x hx)
    (I.map fun p => (Pi.single p.1 (Pi.single p.2 1) : Config 2 (m + n))) hx
  have h₂ := along_affine (split m n) 0 hU hg
    (I.map fun p => (Pi.single p.1 (Pi.single p.2 1) : Config 2 (m + n))) x (by simpa using hx)
  rw [h₁, h₂, add_zero]
  rfl

theorem spacing_tendsto {h : ℕ → Spacing} (hh : Tendsto h atTop atBot) :
    Tendsto (fun k => (h k).val) atTop (𝓝[>] 0) := by
  have he : Tendsto ((↑) : Set.Ioi (0:ℝ) → ℝ) atBot (𝓝[>] 0) := (map_coe_Ioi_atBot 0).le
  exact he.comp hh

/-- All currents split independently, with every position derivative. -/
theorem kernel_splitting (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ) :
    HasPointSplitting K Δ B (kernel K Δ B) := by
  intro m n l I A hA hi v hv r hr
  have hp := permutes_of_conformal (magneticExtension_conformal hν hS h)
  let A' := split m n '' A
  have hA' : IsCompact A' := hA.image (split m n).continuous
  have hi' : ∀ y ∈ A', Injective y := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hi x hx).comp finSumFinEquiv.injective
  obtain ⟨a, _, ha, _, _, hs⟩ := compact_apart hA' hi'
  have hw : Tendsto (fun k j => (r k j).val) atTop (small (Fin m)) :=
    small_tendsto fun j => spacing_tendsto (hr j)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hu := hw.eventually (Metric.tendstoUniformlyOn_iff.mp
    (limitOf_uniform hν hS h ht B l (directions I) hA' hi') ε hε)
  filter_upwards [hu, hw.eventually (small_iff.mpr ⟨a, ha, fun w hw => hw⟩)] with k hk hka x hx
  have hx' : split m n x ∈ A' := ⟨x, hx, rfl⟩
  have he := ends_injective (hv k) hka ((hs _ hx').1.mono (by linarith)) ha
  have h₁ : partialDerivatives I (spinPairKernel K Δ B (v k) (r k) l) x =
      along (directions I) (packed K Δ B (v k) (fun j => (r k j).val) l) (split m n x) :=
    partial_split I (ends_open _ _) (fun y hy => (packed_contDiffAt h B l hy).contDiffWithinAt)
      (fun y hy => pair_packed hp Δ B (v k) (r k) l y hy) he
  have h₂ : partialDerivatives I (polarizedKernel (kernel K Δ B) (v k) l) x =
      limitOf K Δ B l (directions I) (v k) (split m n x) := by
    rw [limitOf_along hν hS h ht B l (directions I) (hv k) (hi' _ hx')]
    refine partial_split I open_injective
      (fun y hy => (value_smooth hν hS h ht B l (hv k) hy).contDiffWithinAt) (fun y hy => ?_)
      (hi' _ hx')
    exact kernel_eq hν hS h ht B finSumFinEquiv (hv k) l
      (fun c => by simp [finSumFinEquiv_apply_left])
      (fun s => by simp [finSumFinEquiv_apply_right])
      ((Equiv.injective_comp finSumFinEquiv y).mp hy)
  have hd := hk (split m n x, v k) ⟨hx', hv k⟩
  rw [h₁, h₂, dist_zero_left, ← dist_eq_norm, dist_comm]
  exact hd

theorem kernel_spin (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n) (hx : Injective x) :
    kernel K Δ B n (spin ∘ l) x = K n l x := by
  let e : Empty ⊕ Fin n ≃ Fin n := Equiv.emptySum Empty (Fin n)
  rw [kernel_eq hν hS h ht B e (u := fun c => c.elim) (fun c => c.elim) l (fun c => c.elim)
    (fun s => rfl) hx, value_empty hν hS h ht B l _ (hx.comp e.injective)]
  exact word_eq (permutes_of_conformal (magneticExtension_conformal hν hS h))
    (hx.comp (e.injective.comp Sum.inr_injective)) (Equiv.refl (Fin n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
