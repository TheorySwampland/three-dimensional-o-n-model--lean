module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Full.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.WeightedPairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Cell

/-! Integration of the uncut coefficient on the magnetic law agrees
exactly with the sum of the three centered Taylor readings. The equality
of coefficients is only used on included tuples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

namespace Full

open Scaling Fixed Fixed.Construction Fixed.Construction.Mesh
open QFTInfra.WightmanAxiom (JointDistribution)
open Response (mesh velocity)
open Response.Root (Weight)
open Response.Flux
open Law.Limit (spacing window)
open Law.Sensor (table intensity measurement)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ c : ℝ} {m : ℕ → ℕ}
    {W : Grid.Window} {H : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {B C M A h L : ℝ} {u : Response.Test} {a : Spacing} {n d : ℕ}

open Scaling.Collision (HasProducts)
open Law (ValidPlan plan)
open Law.Limit (discreteWeight ordinaryWeight WeightedPairing)

section

variable {I E : Type} [Fintype I] [MeasurableSpace E]
    {D : E → Law.Table I} {x : Point 2} {r L' : ℝ} {w v : E → Weight I}

omit [Fintype I] in
theorem sum_valid (hw : ValidPlan μ D x r c B M L w)
    (hv : ValidPlan μ D x r c B M L' v) :
    ValidPlan μ D x r c B M (L+L') (w+v) where
  measurable := hw.measurable
  weights n i b := (hw.weights n i b).add (hv.weights n i b)
  valid := hw.valid
  supported := hw.supported
  scale := hw.scale
  limit := add_nonneg hw.limit hv.limit
  bounded t n hn i hi b := by
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hw.bounded t n hn i hi b)
      (hv.bounded t n hn i hi b))

theorem read_congr {T : Law.Table I} {w v : Weight I}
    (hh : ∀ n ≤ 3, ∀ i, Grid.Included T.layout M n i → ∀ b, w n i b = v n i b) :
    T.rootRead μ M w = T.rootRead μ M v := by
  funext ω
  have he (n : ℕ) (hn : n ≤ 3) : T.layer μ M w n ω = T.layer μ M v n ω := by
    rw [Law.Table.layer,Law.Table.layer]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
    split
    · next hi => simp only [hh n hn i hi]
    · rfl
  exact congrArg₂ (· + ·) (he 2 (by norm_num)) (he 3 le_rfl)

def combined (D : E → Law.Table I) (ψ : RealTest) (h : ℝ) (x : Point 2) : E → Weight I :=
  let w := Law.Taylor.weights D ψ h x
  w 0 + w 1 + w 2

theorem combined_eq {ψ : RealTest} (hd : Law.Design μ D x r c B M)
    (hh : 0 < h) (hs : 2*(h*M) ≤ 1/4) (t : E) :
    (D t).rootRead μ M (combined D ψ h x t) =
      (D t).rootRead μ M (smoothWeight ψ (D t).layout h x 0) := by
  exact read_congr fun _ _ _ hi b =>
    (weight_split (T := (D t).layout) (e := 0) (o := x) ψ (hd.origin t) hh hd.scale (by rw [norm_zero]; exact hh.le) hs hi b).symm

end

def value (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (M Δ : ℝ) (a : Spacing) (hm : HasProducts μ) (u : Response.Test) (x : Point 2) : ℝ :=
  ∑ j, ⟪measurement W H k hk M Δ a x μ u.stream j,Net.probe hm u.left u.right 0⟫

theorem value_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (hM : 1 ≤ M) (hs : 2*(a.val*M) ≤ 1/4) (hm : HasProducts μ)
    (u : Response.Test) (x : Point 2) :
    let D := table W H k hk M Δ a x
    value W H k hk M Δ a hm u x = intensity k a * ∫ t,
      ordinaryWeight μ M (smoothWeight u.stream (D t).layout a.val x 0) (D t) u
        ∂(Grid.Net.law H).toMeasure := by
  intro D
  let P := (Grid.Net.law H).toMeasure
  let F := Net.probe hm u.left u.right 0
  have hr := Law.regular hν hS h
  have hd := Law.Sensor.design W H k hk a x hM hr h.reconstruction h.dilation
  obtain ⟨C,L,hc⟩ := Law.Taylor.smooth u.compact_stream
  have hv (j : Fin 3) := hc.valid hd a.property j
  have hu := sum_valid (hv 0) (hv 1)
  have he : plan μ P D M (intensity k a) (combined D u.stream a.val x) =
      measurement W H k hk M Δ a x μ u.stream 0 +
      measurement W H k hk M Δ a x μ u.stream 1 +
      measurement W H k hk M Δ a x μ u.stream 2 := by
    exact (hu.add (hv 2) hr P (intensity k a)).trans
      (congrArg (· + _) ((hv 0).add (hv 1) hr P (intensity k a)))
  rw [value,Fin.sum_univ_three,← inner_add_left,← inner_add_left,← he]
  refine ((sum_valid hu (hv 2)).pair hr P (intensity k a) F).trans ?_
  refine congrArg (intensity k a * ·) (integral_congr_ae (Eventually.of_forall fun t => ?_))
  change (∫ ω, ((D t).rootRead μ M (combined D u.stream a.val x t) ω - ∫ τ,
    (D t).rootRead μ M (combined D u.stream a.val x t) τ ∂μ.toMeasure) * F ω ∂μ.toMeasure) = _
  rw [combined_eq hd a.property hs]
  unfold ordinaryWeight
  dsimp only
  refine integral_congr_ae ?_
  filter_upwards [Passage.probe_ae hm u] with ω hω
  exact congrArg (_ * ·) hω

open Response.Root (bounded_affine correction_bound)

variable {I : Type} {T : Grid.Table I} {o e : Point 2}

def coefficientBound (C L h M : ℝ) : ℝ :=
  180*C + 50000 * (24*L) * 2^(1+3:ℕ) * (h*M)^1 +
    50000 * (24*L) * 2^(2+3:ℕ) * (h*M)^2

theorem coefficient_nonneg (hc : Law.Taylor.Smooth u.stream C L)
    (hh : 0 < h) (hM : 1 ≤ M) : 0 ≤ coefficientBound C L h M := by
  have hC := hc.positive
  have hL := hc.regular.pos
  unfold coefficientBound
  positivity

theorem smooth_bound (hc : Law.Taylor.Smooth u.stream C L)
    (ht : T.pos T.root = 0) (hh : 0 < h) (hM : 1 ≤ M)
    (he : ‖e‖ ≤ h) (hs : 2 * (h*M) ≤ 1/4) (o : Point 2) :
    Response.Root.Bounded T M (coefficientBound C L h M) (smoothWeight u.stream T h o e) := by
  have hL := hc.regular.pos
  have ha := bounded_affine ht hM hc.positive.le (hc.strain o)
  have hb := correction_bound ht hh hM he (by positivity : 0 ≤ 24 * L)
    (hc.regular.quadratic_bound o (by positivity))
  have hd := correction_bound ht hh hM he (by positivity : 0 ≤ 24 * L)
    (hc.regular.remainder_bound o (by positivity))
  intro n hn i hi b
  rw [weight_split u.stream ht hh hM he hs hi b, coefficientBound, add_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (ha n hn i hi b) (hb n hn i hi b))) (hd n hn i hi b))

def phase (b : Spacing) (H : Grid.Marks) (t : Grid.Net.Public H) : Point 2 :=
  b.val • Mesh.Root.offset t.1

theorem phase_le (b : Spacing) (H : Grid.Marks) (t : Grid.Net.Public H) :
    ‖phase b H t‖ ≤ b.val := by
  rw [phase,norm_smul,Real.norm_of_nonneg b.property.le]
  exact mul_le_of_le_one_right b.property.le (Mesh.Root.norm_offset_le _)

def record (ν : Grid.Law) (z : Spacing → Spacing)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (ℓ M : ℝ)
    (a b : Spacing) (u : Response.Test) (v : Site) (t : Grid.Net.Public H) : ℝ :=
  let T := Grid.Net.table W ν H k ℓ M t
  discreteWeight ν z b v M
    (smoothWeight u.stream T a.val (position b v) (phase b H t)) T u

def price (W : Grid.Window) (k : ℕ) (M h C L : ℝ) : ℝ :=
  let r := Grid.Net.variancePrice W k
  let a := Signal.rate r
  let B := max 2 r
  2 * (coefficientBound C L h M / 4096 *
    Grid.cost a B M (Grid.Net.Index k M) (Grid.powerPrice a B 2))

theorem record_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ)) {ℓ : ℝ} (hℓ : 4 ≤ ℓ)
    (hM : 1 ≤ M) (hs : 2 * (a.val*M) ≤ 1/4) (u : Response.Test)
    (hc : Law.Taylor.Smooth u.stream C L) {b : Spacing} (hba : b.val ≤ a.val)
    (hb : Real.sqrt (∫ σ, Response.Cell.product z b u σ ^ 2 ∂ν.toMeasure) ≤ B)
    (v : Site) (t : Grid.Net.Public H) :
    ‖record ν z W H k ℓ M a b u v t‖ ≤ price W k M a.val C L * B := by
  have ht := Grid.Net.regular_table W H hν hk hℓ M t
  have hB : 1 ≤ max 2 (Grid.Net.variancePrice W k) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  have hw := smooth_bound (u := u) hc ht.center a.property hM
    ((phase_le b H t).trans hba) hs (position b v)
  have hr := Response.Root.centered_lp ht (Signal.rate_pos _) hB hM
    (coefficient_nonneg (u := u) hc a.property hM) hw (p := 2) (by norm_num) (Or.inl rfl)
  exact Passage.translated hν v hr.1 (Passage.product_continuous hS z b u) hr.2 hb

theorem move {U : Grid.Table I} (he : T.pos = U.pos)
    (ψ : RealTest) (h : ℝ) (o e : Point 2) :
    smoothWeight ψ T h o e = smoothWeight ψ U h (o+e) 0 := by
  funext n i b
  have hp : Response.Root.points T h o e n i = Response.Root.points U h (o+e) 0 n i := by
    funext j
    simp [Response.Root.points, he]
  simp only [smoothWeight, Response.Root.correction, hp]

theorem record_tendsto (hp : WeightedPairing ν z μ Δ c m) (hs : StrictMono m)
    (W : Grid.Window) (H : Grid.Marks) (hk : 1 ≤ (k:ℝ)) (hk' : 4 ≤ (k:ℝ))
    (hM : 1 ≤ M) (a : Spacing) (u : Response.Test)
    (v : ℕ → Site) (x : Point 2)
    (hx : Tendsto (fun j => position (spacing a (m j)) (v j)) atTop (𝓝 x))
    (t : Grid.Net.Public H) :
    let D := table (window W c) H k hk M Δ a x t
    Tendsto (fun j => record ν z W H k (m j) M a (spacing a (m j)) u (v j) t)
      atTop (𝓝 (ordinaryWeight μ M (smoothWeight u.stream D.layout a.val x 0) D u)) := by
  intro D
  let b (j) := spacing a (m j)
  let T j := Grid.Net.table W ν H k (m j) M t
  let y j := position (b j) (v j)
  let e j := phase (b j) H t
  have hb : Tendsto (fun j => (b j).val) atTop (𝓝 0) :=
    (show Tendsto (fun n => (spacing a n).val) atTop (𝓝 0) from
      Law.Limit.spacing_vanishing a).comp hs.tendsto_atTop
  have he : Tendsto e atTop (𝓝 0) := by
    have hl := hb.smul_const (Mesh.Root.offset t.1)
    rw [zero_smul] at hl
    exact hl
  have hy : Tendsto (fun j => y j + e j) atTop (𝓝 x) := by
    simpa only [add_zero] using hx.add he
  have ht (j : ℕ) : (T j).pos = D.layout.pos := rfl
  refine hp W H k hk hk' M hM a t u v x
    (fun j => smoothWeight u.stream (T j) a.val (y j) (e j)) _ hx ?_
  intro n _ _ i b'
  simp_rw [move (ht _)]
  exact ((continuous_weight u.stream D.layout a.val n i b').tendsto x).comp hy

end Full

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
