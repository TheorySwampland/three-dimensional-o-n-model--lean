module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Ratio

/-!
# The residual at a fixed ratio and the limit of large ratios

At a fixed ratio the pair minus the centered bonds has an explicit limit.
Both parts approach the current at the origin as the ratio grows, also when
the direction changes with the ratio.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open Stress.Fixed.Gap
open Stress.Fixed.Gap.Screen.Flow (atom atom_local)
open QFTInfra.Field.CorrelationFunction
open QFTInfra.Lattice.MaximalCorrelation renaming translate → move
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {G : Mixed} {Δ C B : ℝ}
    {ξ : ℕ → Site} {v : Point 2} {κ m : ℕ} {y : Config 2 m}

/-- The current in direction i at p, against fixed spins. -/
def current (G : Mixed) (i : Fin 3) (l : Fin m → Fin 2) (p : Point 2) (y : Config 2 m) : ℝ :=
  G (m + 1) (Fin.cons (vector i) (spin ∘ l)) (Fin.cons p y)

/-- The limit of the centered bonds whose far end is at w. -/
def spread (G : Mixed) (v w : Point 2) (l : Fin m → Fin 2) (y : Config 2 m) : ℝ :=
  ∑ i, v i * (1 / 2 * (current G i l 0 y + current G i l w y))

theorem bond_limit_at (hi : Input ν S z μ M W K Δ G) {a : ℕ → Spacing} (ha : Vanishing a)
    (i : Fin 3) (l : Fin m → Fin 2) {w : Point 2}
    (hy : Function.Injective (Fin.cons w y : Config 2 (m + 1))) {x : ℕ → Fin m → Site}
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) {p : ℕ → Site}
    (hp : Tendsto (fun k => position (a k) (p k)) atTop (𝓝 w)) :
    Tendsto (fun k => (a k).val⁻¹ ^ 2 *
      ∫ σ, atom i (move (p k) σ) * spinWord z (a k) l (x k) σ ∂ν.toMeasure) atTop
      (𝓝 (current G i l w y)) := by
  have hc : Tendsto (fun k => position (a k) ∘ (Fin.cons (p k) (x k) : Fin (m + 1) → Site)) atTop
      (𝓝 (Fin.cons w y)) := by
    simp only [position_cons]
    exact hp.finCons (A := fun _ : Fin (m + 1) => Point 2) hx
  exact (lattice_limit hi.separated
    (fun u => (hi.conformal.correlations.smooth (m + 1) u).continuousOn) ha
    (Fin.cons (vector i) (spin ∘ l)) hy hc).congr fun k => word_split ν z (a k) i l (p k) (x k)

theorem centered_pairing (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site)
    (t : Point 2) {F : Observable} (hF : IsBoundedObservable F) :
    pairing ν (centered ξ t) F = ∑ i, t i * (1 / 2 * ((∫ σ, atom i (move 0 σ) * F σ ∂ν.toMeasure) +
      ∫ σ, atom i (move (ξ - Pi.single i 1) σ) * F σ ∂ν.toMeasure)) := by
  have h₁ (i : Fin 3) (p : Site) : Integrable (fun σ => atom i (move p σ) * F σ) ν.toMeasure :=
    (((atom_local i).bounded.translate p).mul hF).integrable ν
  have he (σ : SpinConfiguration 2) : centered ξ t σ * F σ =
      ∑ i, t i * (1 / 2 * (atom i (move 0 σ) * F σ +
        atom i (move (ξ - Pi.single i 1) σ) * F σ)) := by
    have hm (i : Fin 3) : middle ξ i σ = 1 / 2 * (atom i (move 0 σ) +
        atom i (move (ξ - Pi.single i 1) σ)) := by
      have h₀ : move 0 σ = σ := funext fun s => congrArg σ (zero_add s)
      rw [h₀]
      rfl
    simp only [centered, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hi (i : Fin 3) : Integrable (fun σ => t i * (1 / 2 * (atom i (move 0 σ) * F σ +
      atom i (move (ξ - Pi.single i 1) σ) * F σ))) ν.toMeasure :=
    (((h₁ i 0).add (h₁ i (ξ - Pi.single i 1))).const_mul (1 / 2)).const_mul (t i)
  simp only [pairing, he]
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, integral_add (h₁ i _) (h₁ i _)]

/-- The explicit limit of the residual with the direction as coefficient. -/
theorem residual_limit (hi : Input ν S z μ M W K Δ G) (hB : SpinPairMeasurement ν K Δ C B G)
    (hξ : Tendsto (fun j => radius (displacement (ξ j))) atTop atTop)
    (hv : Tendsto (fun j => direction (ξ j)) atTop (𝓝 v)) (hv' : radius v = 1) (κ : ℕ)
    (l : Fin m → Fin 2)
    (hy : Function.Injective (Fin.cons 0 (Fin.cons (((κ : ℝ) + 1)⁻¹ • v) y) : Config 2 (m + 2)))
    {x : ℕ → Fin m → Site}
    (hx : Tendsto (fun j => position (mesh (scale ξ κ j)) ∘ x j) atTop (𝓝 y)) :
    Tendsto (fun j => (scale ξ κ j : ℝ) ^ 2 * pairing ν (residual ν (ξ j) (direction (ξ j)))
      (spinWord z (mesh (scale ξ κ j)) l (x j))) atTop
      (𝓝 (narrow K Δ B κ v l y - spread G v (((κ : ℝ) + 1)⁻¹ • v) l y)) := by
  let w := ((κ : ℝ) + 1)⁻¹ • v
  obtain ⟨hy₁, hy₂⟩ := Fin.cons_injective_iff.mp hy
  have hy₀ : Function.Injective (Fin.cons 0 y : Config 2 (m + 1)) := by
    refine Fin.cons_injective_iff.mpr ⟨?_, (Fin.cons_injective_iff.mp hy₂).2⟩
    rintro ⟨i, hi⟩
    exact hy₁ ⟨i.succ, by rw [Fin.cons_succ, hi]⟩
  have hn := scale_atTop hξ κ
  have ha : Vanishing (mesh ∘ scale ξ κ) := mesh_vanishing.comp hn
  have hp := scale_endpoint hξ hv κ
  have hend (i : Fin 3) : Tendsto (fun j => position (mesh (scale ξ κ j))
      (ξ j - Pi.single i 1)) atTop (𝓝 w) := by
    have hu : Tendsto (fun j => (mesh (scale ξ κ j)).val • (Pi.single i 1 : Point 2)) atTop
        (𝓝 0) := by
      have h := (show Tendsto (fun j => (mesh (scale ξ κ j)).val) atTop (𝓝 0) from ha).smul_const
        (Pi.single i 1 : Point 2)
      rwa [zero_smul] at h
    have h := hp.sub hu
    rw [sub_zero] at h
    refine h.congr fun j => ?_
    funext e
    by_cases he : e = i
    · subst e
      simp [position, mul_sub]
    · simp [position, Pi.single_eq_of_ne he]
  have hzero : Tendsto (fun j => position (mesh (scale ξ κ j)) (0 : Site)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun j => (position_zero _).symm
  have hsum := tendsto_finsetSum Finset.univ fun (i : Fin 3) _ =>
    ((tendsto_pi_nhds.mp hv) i).mul
      (((bond_limit_at hi ha i l hy₀ hx hzero).add
        (bond_limit_at hi ha i l hy₂ hx (hend i))).const_mul (1 / 2))
  refine ((ratio_limit hi hB hξ hv hv' κ l hy hx).sub hsum).congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with j hj
  have hF := spinWord_bounded z (mesh (scale ξ κ j)) l (x j)
  have hs : pairing ν (residual ν (ξ j) (direction (ξ j)))
      (spinWord z (mesh (scale ξ κ j)) l (x j)) =
      pairing ν (pair ν (ξ j) 0) (spinWord z (mesh (scale ξ κ j)) l (x j)) -
        pairing ν (centered (ξ j) (direction (ξ j)))
          (spinWord z (mesh (scale ξ κ j)) l (x j)) := by
    refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_))
      (integral_sub (((pair_bounded ν (ξ j)).mul hF).integrable ν)
        (((centered_bounded (ξ j) _).mul hF).integrable ν))
    exact sub_mul _ _ _
  rw [hs, centered_pairing ν _ _ hF, mul_sub, Finset.mul_sum]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Function.comp_apply, mesh_val hj, inv_inv]
  ring

/-- Both explicit limits agree when the ratio tends to infinity. -/
theorem explicit_zero (hi : Input ν S z μ M W K Δ G) (hB : SpinPairMeasurement ν K Δ C B G)
    {θ : ℕ → ℕ} (hθ : Tendsto θ atTop atTop) {v : ℕ → Point 2} {v₀ : Point 2} (hv : ∀ κ, radius (v κ) = 1)
    (hl : Tendsto v atTop (𝓝 v₀)) (l : Fin m → Fin 2)
    (hy : Function.Injective (withCenter y)) :
    Tendsto (fun κ => narrow K Δ B (θ κ) (v κ) l y -
      spread G (v κ) (((θ κ : ℝ) + 1)⁻¹ • v κ) l y) atTop (𝓝 0) := by
  have hw : Tendsto (fun κ : ℕ => ((θ κ : ℝ) + 1)⁻¹ • v κ) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop.comp hθ))).smul hl
    rwa [zero_smul] at h
  have hcur (i : Fin 3) {p : ℕ → Point 2} (hp : Tendsto p atTop (𝓝 0)) :
      Tendsto (fun κ => current G i l (p κ) y) atTop (𝓝 (current G i l 0 y)) :=
    (((hi.conformal.correlations.smooth (m + 1) _).continuousOn.continuousAt
      ((isOpen_injective_config (m + 1)).mem_nhds hy)).tendsto.comp
        ((continuous_id.finCons (A := fun _ : Fin (m + 1) => Point 2)
          continuous_const).tendsto 0)).comp hp
  have hs : Tendsto (fun κ => spread G (v κ) (((θ κ : ℝ) + 1)⁻¹ • v κ) l y) atTop
      (𝓝 (∑ i, v₀ i * (1 / 2 * (current G i l 0 y + current G i l 0 y)))) :=
    tendsto_finsetSum _ fun i _ => ((tendsto_pi_nhds.mp hl) i).mul
      ((tendsto_const_nhds.add (hcur i hw)).const_mul (1 / 2))
  have hn : Tendsto (fun κ => narrow K Δ B (θ κ) (v κ) l y) atTop
      (𝓝 (∑ i, v₀ i * current G i l 0 y)) := narrow_moving hB hi.conformal hθ hv hl l hy
  have h := hn.sub hs
  have he : (∑ i, v₀ i * current G i l 0 y) -
      ∑ i, v₀ i * (1 / 2 * (current G i l 0 y + current G i l 0 y)) = 0 := by
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
  rwa [he] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
