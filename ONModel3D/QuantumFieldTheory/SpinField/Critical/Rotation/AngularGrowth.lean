module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.InsertionInput

/-! The moment estimate (7) for any component insertion and any
mixed initial word. A single t-dependent scale suffices at every length.
The endpoint constant is independent of t. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped InnerProductSpace

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {i : Fin 3}
  {h : Reflected M (coordinateFieldMirror i)} {k l : ℕ}
  {x : Config 2 k} {y : Config 2 l} {t : ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
  (insertionPointCenters insertionPointCenters_castAdd insertionPointCenters_natAdd
    insertionPointCenters_pos)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (insertionEndpointCenter insertionEndpointCenter_time insertionEndpoint_gap_le_dist
    insertionRowCenter reflectedInsertionRow_endpoint_gap_le_dist)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
  (chainEmbedding chainEmbedding_apply_lt chainEmbedding_apply_ge
    mem_range_chainEmbedding_iff exists_pos_le_finite)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest)
open scoped Topology

variable {μ : FieldLaw N}

def rowProbe (i : Fin 3) (x : Config 2 k) (d : ℕ) (a : Fin k × Fin 2) : RealTest :=
  unitBumpTest (row i x a) (radius d) (radius_pos d)

theorem rowProbe_bump (i : Fin 3) (x : Config 2 k) (d : ℕ) (a : Fin k × Fin 2) :
    IsUnitBumpAt (rowProbe i x d a) (row i x a) (radius d) :=
  isUnitBumpAt_unitBumpTest _ _ _

theorem row_probe_moment (hm : RepresentsMoments μ M) (i : Fin 3) (a : Fin k → Fin N)
    (x : Config 2 k) (d : ℕ) :
    M (k+k) (Fin.append a a) (productTest (probes (mirrorPair i x x) d)) =
      ((∫ ω, ∏ p : Fin k × Fin 2,
        ω (componentTest (a p.1) (rowProbe i x d p)) ∂μ.toMeasure : ℝ) : ℂ) := by
  rw [moment_product hm,mixedMoment]
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  filter_upwards with ω
  rw [Fin.prod_univ_add,Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two,Finset.prod_mul_distrib,Fin.append_left,Fin.append_right,
    probes,mirrorPair,rowProbe,row,ite_true,ite_eq_right (show (1:Fin 2) ≠ 0 by decide)]

theorem PointFamily.norm_row_limit (V : PointFamily h K) (hd : ChartDensity M K)
    (a : Fin k → Fin N) (hx : Positive i x) :
    Tendsto (fun d => ‖M (k+k) (Fin.append a a)
      (productTest (probes (mirrorPair i x x) d))‖) atTop (𝓝 (‖V.vector k a x‖^2)) := by
  have he := V.gram a a hx hx
  have hl := hd.product_limit (Fin.append a a) (hx.pair hx)
    (probes (mirrorPair i x x)) _ radius_tendsto (Eventually.of_forall (probes_bump _))
  rw [show ‖V.vector k a x‖^2 = ‖(K (k+k) (Fin.append a a) (mirrorPair i x x) : ℂ)‖ by
    rw [show (K (k+k) (Fin.append a a) (mirrorPair i x x) : ℂ) = _ from he.symm,
      inner_self_eq_norm_sq_to_K,norm_pow]
    simp]
  exact hl.norm

def OrbitBound (V : PointFamily h K) (t B : ℝ) (D : ℕ → ℝ → ℝ) : Prop :=
  ∀ (j : Fin N) (u : Start N i) (r : ℝ), 0 < r →
    (∀ a, r ≤ u.positions a i) →
    (∀ a b, a ≠ b → r ≤ dist (u.positions a) (u.positions b)) →
    ∀ n : ℕ, ‖V.chain j t u n‖^2 ≤ D u.length r * (1 + (n:ℝ))^(2*u.length) *
      (B * Real.log (Real.exp 1 + n))^n

theorem PointFamily.angular_growth (V : PointFamily h K) (hd : ChartDensity M K)
    (hm : RepresentsMoments μ M) (hg : JointInsertionChainBound μ) :
    ∃ (C : ℝ) (D : ℕ → ℝ → ℝ), 0 < C ∧ (∀ t : ℝ, 0 < t →
      ∃ B : ℝ, 1 ≤ B ∧ B ≤ C * (1+t⁻¹^3) ∧ OrbitBound V t B D) := by
  obtain ⟨C,D,hC,_,hg⟩ := hg
  refine ⟨C,fun k r => D k (r/2),hC,fun t ht => ?_⟩
  obtain ⟨B,hB,hsize,hrow⟩ := hg t ht
  refine ⟨B,hB,hsize,?_⟩
  intro j u r hr hu hpair n
  let z := insertionPointCenters i t n u.positions
  let a := chainLabels j n u.labels
  apply le_of_tendsto (V.norm_row_limit hd a (u.positive.chain ht n))
  filter_upwards [radius_tendsto.eventually_le_const (show 0 < t/8 by positivity),
    radius_tendsto.eventually_le_const (show 0 < r/4 by positivity)] with d hd hd'
  rw [row_probe_moment hm,Complex.norm_real,Real.norm_eq_abs,add_comm (1:ℝ) (n:ℝ)]
  let f := rowProbe i z d
  have hf := rowProbe_bump i z d
  apply hrow n u.length (r/2) (half_pos hr) (fun p => a p.1) f f
    (chainEmbedding n u.length) (rowOrigin i t n) (axis i) (radius d) (norm_axis i) hd
  · intro q
    rw [← row_middle i t n u.positions]
    exact hf _
  · exact fun p => (hf p).hasCompactSupport
  · intro p y
    exact (abs_of_nonneg ((hf p).nonneg y)).le
  · exact fun p => (hf p).mass
  · intro p hp q hq v w hv hw
    exact row_endpoint_gap n ht hr hd hd' hu hpair hp hq
      (Metric.mem_closedBall.mp ((hf p).support hv)) (Metric.mem_closedBall.mp ((hf q).support hw))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
