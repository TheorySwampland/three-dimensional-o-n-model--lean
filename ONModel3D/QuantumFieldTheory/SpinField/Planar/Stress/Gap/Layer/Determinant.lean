module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Exterior

/-!
# The point-source minor estimate

Both endpoint insertions are resampled in the full lattice first.
Their wall representatives are continuous even for bounded Borel
initial data. The number of intermediate walls remains arbitrary.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Layer

open StatisticalMechanics Construction.Visible Construction.WallGate
open QFTInfra.Lattice.MaximalCorrelation (translate)
open Construction.Displacement.Report (wall)

variable {x : Site} {r s N k : ℕ} {X Y : Observable} {C D : ℝ}

theorem mixed_wall (hν : IsFreeBoundaryState betaChi ν)
    (hs : 0 < s) (hr : 0 < r) (hx : 10 * ((s : ℝ) + r) < ‖x‖)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hu : DependsOn X (box s : Set Site)) (hv : DependsOn Y (box r : Set Site)) :
    mixed ν X Y 0 x = ∫ σ, wall s X σ * wall r Y (shift x σ) ∂ν.toMeasure := by
  have ha : Compact.ApartAt ![0,x] ![s,r] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change 10 * ((s : ℝ) + r) < dist (0 : Site) x
      rwa [dist_zero_left]
    · change 10 * ((r : ℝ) + s) < dist x (0 : Site)
      rwa [dist_zero_right, add_comm]
    · exact (hij rfl).elim
  have hp : ∀ i, 0 < ![s,r] i := by intro i; fin_cases i; exact hs; exact hr
  have hb : ∀ i, IsBoundedObservable (![X,Y] i) := by intro i; fin_cases i; exact hX; exact hY
  have hd : ∀ i, DependsOn (![X,Y] i) (box (![s,r] i) : Set Site) := by
    intro i
    fin_cases i
    · exact hu
    · exact hv
  have hz (σ : SpinConfiguration 2) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext u
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  have H := ha.condition hν hp hb hd
  simp only [Transfer.productWord, boxWord, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at H
  refine H.trans (integral_congr_ae (.of_forall fun σ => ?_))
  change wall s X (QFTInfra.Lattice.MaximalCorrelation.translate 0 σ) * wall r Y (shift x σ) = _
  rw [hz]

variable {F G : Fin k → Observable}

theorem determinant (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 < C) (he : Wall.ContinuousEstimate C)
    (hD : 0 < D) (hc : Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) D)
    (hs : 0 < s) (hr : 0 < r)
    (hx : 96 * (Wall.s s N : ℝ) + 10 * r < ‖x‖)
    (hF : ∀ i, IsBoundedObservable (F i)) (hG : ∀ j, IsBoundedObservable (G j))
    (hf : ∀ i, DependsOn (F i) (box (2*s-1) : Set Site))
    (hg : ∀ j, DependsOn (G j) (box (r-1) : Set Site)) :
    |(Matrix.of fun i j => mixed ν (F i) (G j) 0 x).det| ≤
      C ^ k * (∏ i, prediction (F i) (2*s)) * (∏ j, D * prediction (G j) r) *
        (C ^ k / Real.sqrt k.factorial) ^ N := by
  let U i := wall (2*s) (F i)
  let V j := fun σ => wall r (G j) (shift x σ)
  have hu i : Continuous (U i) := Shell.continuous_gibbsAverage (hF i) (hf i)
  have hv j : Continuous (V j) :=
    (Shell.continuous_gibbsAverage (hG j) (hg j)).comp (continuous_shift x)
  have hX (i) := dependsOn_box_mono (Nat.sub_le (2*s) 1) (hf i)
  have hY (j) := dependsOn_box_mono (Nat.sub_le r 1) (hg j)
  have hP : (s : ℝ) ≤ Wall.s s N :=
    Nat.cast_le.mpr (by simpa only [Wall.s_zero] using Wall.s_mono s (Nat.zero_le N))
  have hsep : 10 * (((2*s : ℕ) : ℝ) + r) < ‖x‖ := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hP, hx, Nat.cast_nonneg (α := ℝ) s]
  have hfar : Disjoint (box (96*Wall.s s N)) (move x (box r)) := by
    apply far
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hx, Nat.cast_nonneg (α := ℝ) r]
  have hfar' : Disjoint (box (32*Wall.s s N)) (move x (box (4*r))) := by
    apply far
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hx, Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) (Wall.s s N)]
  have hU (i) : DependsOn (U i) (box (2*s) : Set Site) :=
    (wall_dependsOn (by omega) (hF i).1 (hX i)).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hV (j) : DependsOn (V j) (box (96*Wall.s s N) : Set Site)ᶜ :=
    (wall_support hr (hG j) (hY j) x).mono fun _ hy hz =>
      Finset.disjoint_left.mp hfar hz hy
  let μ m := volumeLaw (N := 2) betaChi (box m) 0 (exterior 0)
  have hlim := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  have hentry (i j) : Tendsto (fun m => ∫ σ, U i σ * V j σ ∂(μ m).toMeasure)
      atTop (𝓝 (mixed ν (F i) (G j) 0 x)) := by
    rw [mixed_wall hν (by omega : 0 < 2*s) hr hsep (hF i) (hG j) (hX i) (hY j)]
    let f : C(SpinConfiguration 2, ℝ) := ⟨_, (hu i).fun_mul (hv j)⟩
    exact ((ProbabilityMeasure.continuous_integral_continuousMap f).tendsto ν).comp hlim
  have hdet := Wall.Approximation.tendsto_det
    (A := fun m => Matrix.of fun i j => ∫ σ, U i σ * V j σ ∂(μ m).toMeasure)
    (B := Matrix.of fun i j => mixed ν (F i) (G j) 0 x) hentry
  refine le_of_tendsto hdet.abs ?_
  filter_upwards [eventually_subset_box (box (96*Wall.s s N)),
    eventually_subset_box (move x (box (4*r)))] with m hm hm'
  have hΩ : move x (box (4*r)) ⊆ box m \ box (32*Wall.s s N) :=
    fun _ hz => Finset.mem_sdiff.mpr ⟨hm' hz, fun h => Finset.disjoint_left.mp hfar' h hz⟩
  have hpred (i) : (∫ σ, |U i σ| ∂(volumeLaw betaChi (box (8*s)) 0
      (exterior 0)).toMeasure) = prediction (F i) (2*s) := by
    rw [prediction_wall (hF i).1, freeCube, show 4 * (2*s) = 8*s by omega]
    rfl
  refine (he s N k hs _ hm U V hu hv hU hV).trans ?_
  simp_rw [hpred]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ?_) (by positivity)
  · exact Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => abs_nonneg _)
      (fun j _ => endpoint hr (hG j) (hY j) hΩ hD hc)
  · exact mul_nonneg (pow_nonneg hC.le _) (Finset.prod_nonneg fun _ _ => prediction_nonneg ..)

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
