module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Charge

/-! A compact dilation at any scale enclosing a specified set of magnetic
points. Its non-scalar strain is supported on a fixed annulus after rescaling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open QFTInfra.CFT
open StressTensor.Charge (Window shell)

variable {n j : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ}
    {y : Config 2 n} {χ : ℝ → ℝ} {f F : Point 2 → ℝ}

/-- For sufficiently small shells, changing the velocity outside a neighborhood
of the selected magnetic point has no effect. -/
theorem mode_congr (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (i : Fin n) (b : Fin 3) {u u' : Point 2 → ℝ} (hu : u =ᶠ[𝓝 (y i)] u') :
    ∀ᶠ k in atTop, mode G l k y i b u = mode G l k y i b u' := by
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hu
  have hlim : Tendsto (fun k => 2 * width k) atTop (𝓝 0) := by
    simpa only [mul_zero] using width_tendsto.const_mul 2
  filter_upwards [hlim.eventually_lt_const hε] with k hk
  unfold mode
  refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => ?_))
  dsimp only
  by_cases hx : x ∈ tsupport (traction G l k y i b)
  · have h := (gate_derivative_support k (y i) (traction_support G l k y i b hx)).1
    rw [show u x = u' x from he ((Metric.mem_closedBall.mp h).trans_lt hk)]
  simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]

/-- Dilation centered at the origin, as observed near one point. -/
def originCharge (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (i : Fin n) (j : ℕ) (y : Config 2 n) : ℝ :=
  dilation G l i j y + ∑ b : Fin 3, y i b * translation G l i b j y

theorem originCharge_eventually (hg : G.IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (h : Apart j y) (v : Fin 3 → RealTest) (c : Fin n → ℝ)
    (hv : ∀ i b, ⇑(v b) =ᶠ[𝓝 (y i)] fun x => c i * x b) :
    ∀ᶠ k in atTop, charge G l v k y = ∑ i, c i * originCharge G l i j y := by
  have hmode (i : Fin n) (b : Fin 3) := mode_congr G l i b (hv i b)
  filter_upwards [eventually_ge_atTop j,
    eventually_all.mpr fun i => eventually_all.mpr (hmode i)] with k hk hm
  rw [charge_eq_sum hg (h.mono hk)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [originCharge, dilation_eq hg h hk, dilation]
  simp only [translation_eq hg h hk, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hm i b, mode_const_mul]
  have he : (fun x : Point 2 => x b) =
      (fun x : Point 2 => (x-y i) b) + (fun _ => y i b * (1:ℝ)) := by
    funext x
    simp [Pi.sub_apply]
  rw [he, mode_add hg (h.mono hk) l i b (u := fun x => (x-y i) b)
    ((continuous_apply b).comp (continuous_id.sub continuous_const))
    continuous_const, mode_const_mul]
  rfl

/-- Integral on the rescaled annulus. Using the matrix entries allows a
literal zero integrand off the shell, even at a collision. -/
def reading (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (y : Config 2 n) (χ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u, t^3 * ∑ a, ∑ b, shell χ u a b * entry G l y a b (t • u)

private theorem scaled_expansion (hg : G.IsConservedTraceless)
    (l : Fin n → Fin 2) (w : Window Δ χ f F) (ht : 0 < t)
    {v : Fin 3 → RealTest} (hv : ∀ b x, v b x = x b * Window.cutoff χ t x)
    {u : Point 2} (h : Function.Injective (Fin.cons (t • u) y)) :
    G (n+1) (Fin.cons (.inr (strain v (t • u))) (.inl ∘ l)) (Fin.cons (t • u) y) =
      ∑ a, ∑ b, shell χ u a b * entry G l y a b (t • u) := by
  rw [entry_expansion hg l h, ← Geometry.Probe.strain_eq, Window.strain_scaled w.smooth ht hv]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.mul_sum, entry_trace hg l h, add_zero]

private theorem scaled_integral (F : Point 2 → ℝ) (ht : 0 < t) :
    (∫ x, F x) = ∫ u, t^3 * F (t • u) := by
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [integral_const_mul, Measure.integral_comp_smul, hdim, smul_eq_mul,
    abs_of_pos (by positivity), mul_inv_cancel_left₀ (by positivity)]

/-- Shrinking the deletion around the magnetic points does not affect the
strain integral on a separated annulus. -/
theorem reading_eventually (hg : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (w : Window Δ χ f F) (ht : 0 < t) {v : Fin 3 → RealTest}
    (hc : ∀ b, HasCompactSupport ⇑(v b)) (hv : ∀ b x, v b x = x b * Window.cutoff χ t x)
    (hd : ∀ u ∈ tsupport (shell χ), Function.Injective (Fin.cons (t • u) y)) :
    ∀ᶠ k in atTop, charge G l v k y = reading G l y χ t := by
  let P := fun u : Point 2 => (Fin.cons (t • u) y : Config 2 (n+1))
  have hP : Continuous P :=
    (show Continuous (fun u : Point 2 => t • u) by fun_prop).finCons (A := fun _ : Fin (n+1) => Point 2)
      (continuous_const (y := y))
  have hS : IsCompact (P '' tsupport (shell χ)) := w.shell_compact.isCompact.image hP
  have hi : ∀ z ∈ P '' tsupport (shell χ), Function.Injective z := by
    rintro _ ⟨u, hu, rfl⟩
    exact hd u hu
  filter_upwards [apart_eventually hS hi] with k hk
  let m := fun x : Point 2 => collisionMask n k (Fin.cons x y)
  have hsep : ∀ x ∈ tsupport m, Function.Injective (Fin.cons x y) := by
    have h : Continuous (fun x : Point 2 => (Fin.cons x y : Config 2 (n+1))) :=
      continuous_id.finCons (A := fun _ : Fin (n+1) => Point 2) continuous_const
    exact fun x hx => (collisionMask_cuts n k).2 _
      (tsupport_comp_subset_preimage (collisionMask n k) h hx)
  rw [charge, ← (integrable_masked hg l hc (collisionMask_first n k y) hsep).2,
    scaled_integral _ ht, reading]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  by_cases hu : u ∈ tsupport (shell χ)
  · have hm : collisionMask n k (Fin.cons (t • u) y) = 1 :=
      (hk (P u) ⟨u, hu, rfl⟩).mask_one
    rw [hm, one_mul, scaled_expansion hg.stress l w ht hv (hd u hu)]
  have hz := image_eq_zero_of_notMem_tsupport hu
  by_cases hx : t • u ∈ tsupport m
  · rw [scaled_expansion hg.stress l w ht hv (hsep _ hx)]
    simp [hz]
  have hm : collisionMask n k (Fin.cons (t • u) y) = 0 :=
    show m (t • u) = 0 from image_eq_zero_of_notMem_tsupport hx
  simp [hz, hm]

/-- A cutoff constant near every magnetic point measures exactly the sum of
the enclosed charges, with the indicated local constants. -/
theorem reading_eq (hg : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (h : Apart j y) (w : Window Δ χ f F) (ht : 0 < t) (c : Fin n → ℝ)
    (hc : ∀ i, Window.cutoff χ t =ᶠ[𝓝 (y i)] fun _ => c i)
    (hd : ∀ u ∈ tsupport (shell χ), Function.Injective (Fin.cons (t • u) y)) :
    reading G l y χ t = ∑ i, c i * originCharge G l i j y := by
  obtain ⟨v, hv, he⟩ := Window.exists_velocity w.smooth w.outer ht
  have hu (i : Fin n) (b : Fin 3) : ⇑(v b) =ᶠ[𝓝 (y i)] fun x => c i * x b := by
    filter_upwards [hc i] with x hx
    rw [he, hx, mul_comm]
  obtain ⟨k, h₁, h₂⟩ := ((reading_eventually hg l w ht hv he hd).and
    (originCharge_eventually hg l h v c hu)).exists
  exact h₁.symm.trans h₂

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
