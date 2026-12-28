module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Packet

/-!
# Collision estimates for a signed pair

The finite annulus measure is dominated moment by moment by the full
lattice law after replacing all magnetic labels by the first one.
Squaring the packet then costs the same positive collision integral
as for a single endpoint.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m r : ℕ} {X : ℕ → Observable}


open Report (tuples size regionAt)

variable {s : ℕ} {Y : Finset (Fin m → Site)} {p : (Fin m → Site) → ℝ}

theorem finite_square (hν : IsFreeBoundaryState betaChi ν)
    (hy : ∀ y ∈ Y, ∀ i, y i ∈ annulus 128 s)
    (z : Spacing → Spacing) (b : Spacing) (l : Fin m → Fin 2) :
    (∫ σ, |polynomial z b l Y p σ| ∂(localLaw s).toMeasure)^2 ≤
      ∫ σ, (polynomial z b (fun _ => 0) Y (fun y => |p y|) σ)^2 ∂ν.toMeasure := by
  refine (integral_abs_sq_le (localLaw s) (polynomial_continuous z b l Y p)).trans ?_
  rw [polynomial_square, polynomial_square]
  refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
  have hm (i) : Fin.append u v i ∈ annulus 128 s := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact hy u hu j
    · rw [Fin.append_right]
      exact hy v hv j
  have he : Fin.append (fun _ : Fin m => (0 : Fin 2)) (fun _ : Fin m => 0) = fun _ => 0 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, he]
  exact mul_le_mul_of_nonneg_left (spinKernel_volume_limit_le hν
    (Ω := fun _ => annulus 128 s) (out := localLaw s) tendsto_const_nhds
    (.of_forall fun _ => hm) z b _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem Dominated.square {F : Observable} (hd : Dominated ν s F C)
    (hν : IsFreeBoundaryState betaChi ν) (z : Spacing → Spacing) (b : Spacing)
    (l : Fin m → Fin 2) (p : (Fin m → Site) → ℝ) :
    let Y := tuples m (Report.window 128 s)
    pairing ν F (polynomial z b l Y p) ^ 2 ≤ C ^ 2 *
      ∫ σ, polynomial z b (fun _ => 0) Y (fun y => |p y|) σ ^ 2 ∂ν.toMeasure := by
  intro Y
  have hy (y) (h : y ∈ Y) (i) : y i ∈ Report.window 128 s := Fintype.mem_piFinset.mp h i
  have hs := polynomial_dependsOn (Y := Y) (q := p) z b l (fun y h _ => hy y h)
  have h := hd _ (polynomial_bounded z b l Y p) hs
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (finite_square hν
    (fun y h i => Report.window_annulus _ _ (hy y h i)) z b l) (sq_nonneg _)

theorem collision (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (hc : 0 < C) (he : ∀ᶠ k in atTop, Dominated ν (size v (n k)) (X k) C)
    (l : Fin m → Fin 2) {g : Fin m → RealTest} (hg : ∀ i, HasCompactSupport ⇑(g i))
    (hgn : ∀ i x, 0 ≤ g i x) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ k in atTop, ∀ p : (Fin m → Site) → ℝ,
      let Y := tuples m (regionAt 128 v (n k))
      let b := mesh (n k)
      (∀ y ∈ Y, |p y| ≤ b.val ^ (3*m) * magneticWeight g (position b ∘ y)) →
      |pairing ν (X k) (polynomial z b l Y
        (fun y => p y * (1 - pairMask m r (position b ∘ y))))| < d := by
  let u : Fin m → Fin 2 := fun _ => 0
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have ht := Report.collision_small hν hS h ha (Fin.append u u) (append_compact hg)
    (show 0 < d ^ 2 / C ^ 2 by positivity)
  filter_upwards [ht] with r hr
  filter_upwards [hr,he] with k hk hk' p Y b hp
  let q := fun y => p y * (1 - pairMask m r (position b ∘ y))
  have hq (y) (hy : y ∈ Y) : |q y| ≤ b.val ^ (3*m) *
      ((1 - pairMask m r (position b ∘ y)) * magneticWeight g (position b ∘ y)) := by
    have h' := sub_nonneg.mpr (pairMask_mem_Icc m r (position b ∘ y)).2
    dsimp only [q]
    rw [abs_mul, abs_of_nonneg h', mul_comm (1 - _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp y hy) h'
  have hs := polynomial_square_le (Mesh.input_of_free hν).positive z u r hg hgn hq
  apply abs_lt_of_sq_lt_sq _ hd.le
  exact ((hk'.square hν z b l q).trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))).trans_lt
    ((lt_div_iff₀' (pow_pos hc _)).mp ((le_abs_self _).trans_lt hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
