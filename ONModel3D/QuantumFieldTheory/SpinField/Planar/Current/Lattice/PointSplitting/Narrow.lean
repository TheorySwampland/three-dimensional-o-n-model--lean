module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Unfold

/-!
# A narrow continuum pair with one end at the origin

The center of the pair tends to the origin together with its width. The
given splitting is uniform on compact sets, so the limit is the current at
the origin contracted with the direction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Fixed.Gap Stress.Fixed.Construction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K : Kernel 2} {G : Mixed}
    {Δ C B : ℝ} {n : ℕ}

/-- Half of the width at the integer ratio κ + 1. -/
def half (κ : ℕ) : Spacing := ⟨(2 * ((κ : ℝ) + 1))⁻¹, by show (0 : ℝ) < _; positivity⟩

theorem half_vanishing : Vanishing half := by
  have h : Tendsto (fun κ : ℕ => 2 * ((κ : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
  exact tendsto_inv_atTop_zero.comp h

theorem flow_sum (hG : ScalarCurrentKernel.IsConserved G) (l : Fin n → Label)
    {x : Config 2 (n + 1)} (hx : Function.Injective x) (v : Point 2) :
    G (n + 1) (Fin.cons (.inr ((), v)) l) x =
      ∑ i, v i * G (n + 1) (Fin.cons (vector i) l) x := by
  have h := (hG (n + 1) (Fin.cons (vector 0) l) x hx 0 ()).1
  simp only [Function.update_eq_self, Fin.update_cons_zero] at h
  let f : Point 2 →ₗ[ℝ] ℝ := IsLinearMap.mk' _ h
  have hv : v = ∑ i, v i • axis i := by
    funext j
    simp [axis, Finset.sum_apply, Pi.single_apply]
  change f v = ∑ i, v i * f (axis i)
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

/-- The pair of width 1 / (κ + 1) from the origin along v. -/
def narrow (K : Kernel 2) (Δ B : ℝ) (κ : ℕ) (v : Point 2) (l : Fin n → Fin 2)
    (y : Config 2 n) : ℝ :=
  Insertion.pair K Δ B (half κ).val v ((half κ).val • v) l y

theorem narrow_moving (hB : SpinPairMeasurement ν K Δ C B G)
    (hG : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) {θ : ℕ → ℕ}
    (hθ : Tendsto θ atTop atTop) {v : ℕ → Point 2} {v₀ : Point 2}
    (hv : ∀ κ, radius (v κ) = 1) (hl : Tendsto v atTop (𝓝 v₀))
    (l : Fin n → Fin 2) {y : Config 2 n} (hy : Function.Injective (withCenter y)) :
    Tendsto (fun κ => narrow K Δ B (θ κ) (v κ) l y) atTop
      (𝓝 (∑ i, v₀ i * G (n + 1) (Fin.cons (vector i) (spin ∘ l)) (withCenter y))) := by
  let q (p : Point 2) : Config 2 (1 + n) := Fin.append ![p] y
  have hq : Continuous q := by
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [q, Fin.append_left]
      rw [Subsingleton.elim j 0]
      exact continuous_id
    · simp only [q, Fin.append_right]
      exact continuous_const
  have hq₀ : Function.Injective (q 0) := by
    obtain ⟨hp, hi⟩ := Fin.cons_injective_iff.mp hy
    refine Fin.append_injective_iff.mpr ⟨Function.injective_of_subsingleton _, hi,
      fun i j he => hp ⟨j, ?_⟩⟩
    rw [Subsingleton.elim i 0] at he
    exact he.symm
  obtain ⟨A, hA, hm, hu⟩ := exists_compact_subset (isOpen_injective_config (1 + n)) hq₀
  have hp : Tendsto (fun κ => (half (θ κ)).val • v κ) atTop (𝓝 0) := by
    have h := (show Tendsto (fun κ => (half (θ κ)).val) atTop (𝓝 0) from half_vanishing.comp hθ).smul hl
    rwa [zero_smul] at h
  have hx := (hq.tendsto 0).comp hp
  have hs := hB.splitting 1 n l [] A hA (fun _ h => hu h) (fun κ => ![v κ])
    (fun κ j => by rw [Subsingleton.elim j 0]; exact hv κ) (fun κ => ![half (θ κ)])
    (fun j => by
      rw [Subsingleton.elim j 0]
      exact NonGaussian.Ratio.tendsto_atBot_of_vanishing (half_vanishing.comp hθ))
  have hd : Tendsto (fun κ => narrow K Δ B (θ κ) (v κ) l y -
      Insertion.flow G (v κ) l ((half (θ κ)).val • v κ) y) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hs ε hε,
      hx.eventually (mem_interior_iff_mem_nhds.mp hm)] with κ hκ hmem
    have h := hκ _ hmem
    rw [dist_comm] at h
    convert h using 2
    change _ = spinPairKernel K Δ B ![v κ] ![half (θ κ)] l (q ((half (θ κ)).val • v κ)) -
      polarizedKernel G ![v κ] l (q ((half (θ κ)).val • v κ))
    rw [Insertion.spinPair_single, Insertion.polarized_single]
    rfl
  have hcont : Continuous fun p : Point 2 => (Fin.cons p y : Config 2 (n + 1)) :=
    continuous_id.finCons (A := fun _ : Fin (n + 1) => Point 2) continuous_const
  have hc₀ (i : Fin 3) : Tendsto (fun κ => G (n + 1) (Fin.cons (vector i) (spin ∘ l))
      (Fin.cons ((half (θ κ)).val • v κ) y)) atTop
      (𝓝 (G (n + 1) (Fin.cons (vector i) (spin ∘ l)) (withCenter y))) :=
    (((hG.correlations.smooth (n + 1) _).continuousOn.continuousAt
      ((isOpen_injective_config (n + 1)).mem_nhds hy)).tendsto.comp (hcont.tendsto 0)).comp hp
  have hc := tendsto_finsetSum Finset.univ fun (i : Fin 3) _ =>
    ((tendsto_pi_nhds.mp hl) i).mul (hc₀ i)
  have h := hd.add hc
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [((hcont.tendsto 0).comp hp).eventually
    ((isOpen_injective_config (n + 1)).mem_nhds hy)] with κ hκ
  have hf : Insertion.flow G (v κ) l ((half (θ κ)).val • v κ) y =
      ∑ i, v κ i * G (n + 1) (Fin.cons (vector i) (spin ∘ l))
        (Fin.cons ((half (θ κ)).val • v κ) y) := flow_sum hG.conserved (spin ∘ l) hκ (v κ)
  rw [hf, sub_add_cancel]

/-- The case of a fixed direction. -/
theorem narrow_limit (hB : SpinPairMeasurement ν K Δ C B G)
    (hG : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) {v : Point 2} (hv : radius v = 1)
    (l : Fin n → Fin 2) {y : Config 2 n} (hy : Function.Injective (withCenter y)) :
    Tendsto (fun κ => narrow K Δ B κ v l y) atTop
      (𝓝 (∑ i, v i * G (n + 1) (Fin.cons (vector i) (spin ∘ l)) (withCenter y))) :=
  narrow_moving hB hG tendsto_id (fun _ => hv) tendsto_const_nhds l hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
