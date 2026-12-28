module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Cubic.Reading

/-! # Convergence of arbitrary mixed words of cubic insertions and spins -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Cubic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C p : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {c : Part} {Y Z : Local c n}

open Shell.Visitor (Schedule Uniform physical)

variable {m : ℕ} {y : Config 2 m} {q : ℕ → Fin m → Site}

open Construction.Displacement.Report (SingleBox)
theorem product_limit {b : Fin m → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ i, ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, |b i j| ≤ A)
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun j => (∏ i, b i j) * g j) atTop (𝓝 0) := by
  choose A _ hA using h
  have ht := hg.norm.const_mul (∏ i, A i)
  rw [norm_zero,mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_all.mpr hA] with j he
  rw [norm_mul,Real.norm_eq_abs,Finset.abs_prod]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => he i)) (norm_nonneg _)

theorem kernel_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hp : 3 ≤ p)
    (he : ∀ c, ClosedAt ν (magneticTests z) c p ∧ Visible ν z (magneticProbe K Δ B) c p)
    (hn : Tendsto n atTop atTop)
    (l : Fin m → Letter n) (hl : ∀ i, Allowed p (l i))
    (hy : Function.Injective y)
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ q j) atTop (𝓝 y)) :
    Tendsto (fun j => PointSource.reading ν (source z) l j (q j) -
      (∏ i, coefficient ν Δ (l i) j) * Multiple.kernel ν z Δ B m (symbol ∘ l) y)
      atTop (𝓝 0) := by
  obtain ⟨R,C,hr,hm,hu,_⟩ := Magnetic.select_matched_uniform hν hS h ht B hn
    (P := fun _ _ _ => True) (fun _ => .of_forall fun _ => .of_forall fun _ => trivial)
  choose Y hY hd hP using representative hν hS h hn hr hu
  have hN (c) (Z : Local c n) (hz : Z.Degree p) :
      (Z.perturb 1 ((Y c).scale (Z.read ν Δ n))).source.Null :=
    projected_null hν hS h ht hB hb hp (he c).1 (he c).2 hn hz (hd c) (hP c)
      one_pos (unit_ratio hn)
  choose d hd' using fun i => degree hν hS h ht hn (hl i)
  have h₁ := replace_smul hν ht hn (U := source z ∘ l) (V := projected ν z Δ Y ∘ l)
    (p := d) hd' (fun i => null Y hN (hl i)) (W := Polar.family hn hr ∘ symbol ∘ l)
    (fun i => coefficient ν Δ (l i)) (fun i => projected_eq hn hr Y hY (l i)) hy hx
  have h₂ := Polar.moving hm hν hS h ht hn hr hy hx (symbol ∘ l)
    (fun i => symbol_symm (l i))
  have hg := h₂.sub_const (Multiple.kernel ν z Δ B m (symbol ∘ l) y)
  rw [sub_self] at hg
  have h₃ := product_limit (b := fun i => coefficient ν Δ (l i))
    (fun i => coefficient_bound hν hS h hB hb (fun c => (he c).2) hn (hl i))
    hg
  have ht := h₁.add h₃
  rw [add_zero] at ht
  refine ht.congr fun j => ?_
  simp only [PointSource.reading,Function.comp_apply,id_eq,mul_sub]
  ring

/-- In any separated mixed word, every local cubic observable below
one common threshold may be replaced by its measured stress component.
The coefficients need not have limits of their own. -/
theorem mixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hs : SingleBox ν) :
    ∃ p : ℝ, 3 < p ∧ p ≤ 4 ∧ ∀ (n : ℕ → ℕ), Tendsto n atTop atTop →
      ∀ (m : ℕ) (l : Fin m → Letter n), (∀ i, Allowed p (l i)) →
      ∀ y : Config 2 m, Function.Injective y → ∀ q : ℕ → Fin m → Site,
        Tendsto (fun j => position (mesh (n j)) ∘ q j) atTop (𝓝 y) →
        Tendsto (fun j => PointSource.reading ν (source z) l j (q j) -
          (∏ i, coefficient ν Δ (l i) j) * Multiple.kernel ν z Δ B m (symbol ∘ l) y)
          atTop (𝓝 0) := by
  obtain ⟨p,hp,hp',he⟩ := cubic_range hν hS h ht hB hb hs
  exact ⟨p,hp,hp',fun _ hn _ l hl _ hy _ hx =>
    kernel_limit hν hS h ht hB hb hp.le he hn l hl hy hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Cubic
end
