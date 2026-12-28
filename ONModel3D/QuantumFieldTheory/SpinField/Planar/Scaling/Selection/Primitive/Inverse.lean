module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Inverse.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear
public import UniqueCFT.Analysis.Rigidity.Approx.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a single radius for the known data and a smaller radius
for the unknown correction. Only the finite list of chosen observations
needs a common factorial estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse

open PowerSeries Selection.Terminal Selection.Branch Filter Topology
open UniqueCFT.Rigidity.Approx (Conv Bound)

variable {ι α : Type} [Fintype ι] {ρ ε B : ℝ} {x : Series}

theorem small_of_bound (h : Bound x Finsupp.degree ρ B) : Small (envelope ρ x) B := by
  classical
  let u : ℕ → Unit →₀ ℕ := Finsupp.single ()
  have hu : Function.Injective u := by
    intro m n hm
    simpa only [u,Finsupp.single_eq_same] using DFunLike.congr_fun hm ()
  intro N
  have ht := h ((Finset.range N).image u)
  rw [Finset.sum_image hu.injOn] at ht
  simp only [u,Finsupp.degree_single] at ht
  simp only [mass,coeff_envelope]
  exact ht

theorem eventually_bound (hx : Conv x) :
    ∃ B ≥ (0:ℝ), ∀ᶠ ρ in 𝓝[>] (0:ℝ), Small (envelope ρ x) B := by
  obtain ⟨r,hr,b,hb⟩ := hx
  refine ⟨b,hb.nonneg,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with ρ hρ hl
  exact small_of_bound (hb.mono (le_of_lt hρ) (le_of_lt hl))

theorem common_radius {g p : ι → Series} {U : Matrix ι ι Series} {r : ℕ}
    (hg : ∀ i, Conv (g i)) (hp : ∀ i, Conv (p i)) (hz : ∀ i, constantCoeff (p i) = 0)
    (hu : ∀ i j, Conv (U i j)) (hr : 0 < r) (hε : 0 < ε) :
    ∃ ρ > (0:ℝ), ∃ D : ι → ℝ, (∀ i, 0 ≤ D i) ∧
      (∀ i, Small (envelope ρ (g i)) (D i)) ∧
      (∀ i, Small (envelope ρ (p i)) ε) ∧ (∀ i j, Small (envelope ρ (X^r * U i j)) ε) := by
  choose D hD hd using fun i => eventually_bound (hg i)
  have he : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i, Small (envelope ρ (g i)) (D i) :=
    eventually_all.mpr hd
  have hf : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i, Small (envelope ρ (p i)) ε :=
    eventually_all.mpr fun i => ((hp i).eventually_small (hz i) hε).mono fun _ h => small_of_bound h
  have ht : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i j, Small (envelope ρ (X^r * U i j)) ε := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hw : Conv (X^r * U i j) := ((Conv.X ()).pow _).mul (hu i j)
    have h0 : constantCoeff (X^r * U i j) = 0 := by
      rw [map_mul,map_pow,constantCoeff_X,zero_pow hr.ne',zero_mul]
    exact (hw.eventually_small h0 hε).mono fun _ h => small_of_bound h
  obtain ⟨ρ,hρ,he,hf,ht⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (he.and (hf.and ht))).exists
  exact ⟨ρ,hρ,D,hD,he,hf,ht⟩

theorem uniform_growth {T : Observation ι α} (hg : Growth T) (z : ι → α) :
    ∃ c > (0:ℝ), ∀ i, ∀ v : List ι,
      ‖T.seed (v.foldl T.shift (z i))‖ ≤ c^(v.length+1) * v.length.factorial := by
  choose B hb ht using fun i => hg (z i)
  have h : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => (hb i).le
  refine ⟨(∑ i, B i)+1,by positivity,fun i v => ?_⟩
  refine (ht i v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hb i).le ?_ _) (Nat.cast_nonneg _))
  exact (Finset.single_le_sum (f := B) (fun j _ => (hb j).le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)

theorem small_ratio (hρ : 0 < ρ) (hB : 0 ≤ B) (m : ℕ) :
    ∃ θ ∈ Set.Ioc (0:ℝ) 1, B * θ^(m+1) ≤ (θ*ρ)^m := by
  let θ := min 1 (ρ^m / (B+1))
  have hθ : 0 < θ := lt_min one_pos (by positivity)
  have hb : B * θ ≤ ρ^m := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hθ.le).trans
      ((le_div_iff₀ (by positivity : 0 < B+1)).mp (min_le_right _ _))
  refine ⟨θ,⟨hθ,min_le_left _ _⟩,?_⟩
  rw [mul_pow,pow_succ,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg hθ.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse
end

/-! One step of the uniform partial-sum estimate. The defect for
each order uses a different truncated input. A common majorant bounds
the sum because the defect degrees are distinct. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse

open PowerSeries Selection.Terminal Selection.Linear

variable {ι α : Type} [Fintype ι] {T : Observation ι α} {a : Arc ι}
    (R : Recurrence T a) {ρ θ c : ℝ} {N : ℕ}

def comparison (ρ θ c : ℝ) (N : ℕ) : Scalar :=
  ∑ i, (envelope ρ (T.lift a (R.z i)) +
    major c (Inverse.control R.p R.U R.v R.r N ρ θ) 0)

theorem comparison_positive (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (hc : 0 ≤ c) (N : ℕ) :
    Positive (comparison R ρ θ c N) :=
  Positive.sum fun _ => (envelope_positive hρ _).add
    (positive_major (control_center R.centered (Nat.zero_lt_of_lt R.order))
      (control_positive hρ hθ) hc _)

theorem comparison_small (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (hc : 0 < c) {D : ι → ℝ}
    (hd : ∀ i, Small (envelope ρ (T.lift a (R.z i))) (D i))
    (hk : Small (Inverse.control R.p R.U R.v R.r N ρ θ) (1/(2*c))) :
    Small (comparison R ρ θ c N) (∑ i, (D i+2*c)) :=
  Small.sum fun i => (hd i).add (small_major
    (control_center R.centered (Nat.zero_lt_of_lt R.order)) (control_positive hρ hθ) hc hk)

theorem transfer (hρ : 0 < ρ) (hθ : θ ∈ Set.Ioc (0:ℝ) 1) (hc : 0 < c)
    (ht : ∀ i, ∀ w : List ι, ‖T.seed (w.foldl T.shift (R.z i))‖ ≤
      c^(w.length+1) * w.length.factorial) {n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (∑ j, ‖coeff n (R.v j)‖) * (θ*ρ)^n * (θ*ρ)^(R.r+R.k) ≤
      R.B * θ^(R.r+R.k+1) * coeff (R.r+n+R.k) (comparison R ρ θ c N) := by
  have hθ' : θ ∈ Set.Icc (0:ℝ) 1 := ⟨hθ.1.le,hθ.2⟩
  have hq := mul_pos hθ.1 hρ
  obtain ⟨b,hb,hs⟩ := R.step n hn
  rw [mul_assoc,← pow_add,show n+(R.r+R.k) = R.r+n+R.k by omega,mul_assoc R.B]
  refine (mul_le_mul_of_nonneg_right hs (pow_nonneg hq.le _)).trans ?_
  rw [mul_assoc,Finset.sum_mul,comparison,map_sum]
  refine mul_le_mul_of_nonneg_left ?_ R.positive.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_add,mul_add,map_sub]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hq.le _)).trans ?_
  rw [add_mul]
  refine add_le_add (envelope_bound hρ.le hθ' _ (by omega)) ?_
  have hc' (d) : (∑ j, ‖coeff d (b (MvPowerSeries.X j))‖ * (θ*ρ)^d) ≤
      θ^(shift R.r R.k n d) * coeff d (Inverse.control R.p R.U R.v R.r N ρ θ) := by
    simp only [hb]
    exact control_bound hρ.le hθ' hn hnN _ _
  have hh := weighted_estimate hq.le hθ' (shift_weight R.order hn)
    (control_positive hρ.le hθ.1.le) (control_center R.centered (Nat.zero_lt_of_lt R.order))
    hc.le (ht i) hc' [] (R.r+n+R.k)
  simpa only [List.foldl_nil,List.length_nil,shift_order] using hh

theorem improve (hρ : 0 < ρ) (hθ : θ ∈ Set.Ioc (0:ℝ) 1) (hc : 0 < c)
    (ht : ∀ i, ∀ w : List ι, ‖T.seed (w.foldl T.shift (R.z i))‖ ≤
      c^(w.length+1) * w.length.factorial) {D : ℝ}
    (hD : Small (comparison R ρ θ c N) D)
    (hm : R.B * D * θ^(R.r+R.k+1) ≤ (θ*ρ)^(R.r+R.k)) :
    size (θ*ρ) R.v (N+1) ≤ 1 := by
  let f (n : ℕ) := R.r+n+R.k
  have hi : Function.Injective f := fun i j h => Nat.add_left_cancel (Nat.add_right_cancel h)
  have hpos := comparison_positive R hρ.le hθ.1.le hc.le N
  have hd := hpos.sum_le hD ((Finset.range (N+1)).image f)
  rw [Finset.sum_image hi.injOn] at hd
  have hb := mul_pos R.positive (pow_pos hθ.1 (R.r+R.k+1))
  apply le_of_mul_le_mul_right _ (pow_pos (mul_pos hθ.1 hρ) (R.r+R.k))
  rw [one_mul,size,Finset.sum_mul]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hd hb.le) ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    by_cases h : n = 0
    · subst n
      simp only [coeff_zero_eq_constantCoeff_apply,R.vanishes,norm_zero,Finset.sum_const_zero,
        zero_mul]
      exact mul_nonneg hb.le (hpos _)
    exact transfer R hρ hθ hc ht (Nat.pos_of_ne_zero h) (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  rw [mul_right_comm]
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse
end

/-! An isolated formal stationary arc is convergent. The proof
bounds all finite prefixes of its unknown correction at one radius.
It uses only the formal control law and factorial estimates at the
initial state. No analytic solution operator on a path space enters. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse

open PowerSeries Selection.Terminal Selection.Branch Selection.Projection
open Selection.Rank Selection.Geometric Selection.Linear
open UniqueCFT.Rigidity.Approx (Conv)

variable {ι α : Type} [Fintype ι] {T : Observation ι α} {a : Arc ι}

theorem positive_radius (R : Recurrence T a) (hg : Growth T) :
    ∃ ρ > (0:ℝ), ∀ N, size ρ R.v N ≤ 1 := by
  obtain ⟨c,hc,ht⟩ := uniform_growth hg R.z
  obtain ⟨ε,he,he'⟩ := small_tolerance ι (show 0 < 1/(2*c) by positivity)
  obtain ⟨ρ,hρ,D,hD,hd,hp,hu⟩ := common_radius R.reading R.initial R.centered R.columns
    (Nat.zero_lt_of_lt R.order) he
  have hB : 0 ≤ R.B * ∑ i, (D i+2*c) :=
    mul_nonneg R.positive.le (Finset.sum_nonneg fun i _ => add_nonneg (hD i) (by positivity))
  obtain ⟨θ,hθ,hm⟩ := small_ratio hρ hB (R.r+R.k)
  refine ⟨θ*ρ,mul_pos hθ.1 hρ,fun N => ?_⟩
  induction N with
  | zero => simp [size]
  | succ N ih =>
    have hh := control_small hρ.le hθ.1.le hp hu ih he'
    exact improve R hρ hθ hc ht (comparison_small R hρ.le hθ.1.le hc hd hh) hm

theorem converges (R : Recurrence T a) (hg : Growth T) (i : ι) :
    Conv (a (MvPowerSeries.X i)) := by
  obtain ⟨ρ,hρ,hs⟩ := positive_radius R hg
  have hv (j) : Conv (R.v j) := by
    apply conv_of_estimate hρ zero_le_one one_pos
    intro d
    rw [one_pow,one_mul,Finsupp.unique_single d,Finsupp.degree_single]
    let n := d ()
    change ‖coeff n (R.v j)‖ * ρ^n ≤ 1
    refine (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun k => ‖coeff n (R.v k)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)) (pow_nonneg hρ.le n)).trans ?_
    refine le_trans ?_ (hs (n+1))
    exact Finset.single_le_sum (f := fun l => (∑ k, ‖coeff l (R.v k)‖) * ρ^l)
      (fun _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hρ.le _))
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  rw [R.factor]
  exact (R.initial i).add (((Conv.X ()).pow _).mul
    (Conv.sum _ fun j _ => (R.columns i j).mul (hv j)))

variable [CommRing α] [Algebra ℂ α] {F : ι → Formal ι}

theorem isolated (H : ObservationAlgebra T) (hg : Growth T) (ht : Includes T)
    (hr : Reads F T.response) (hj : JetReading F T) : IsolatedConverges F := by
  intro β _ v hv _ b hb hf hc hi
  obtain ⟨R⟩ := recurrence H hr ht hj hb hf hv hc hi
  exact converges R hg

theorem probe (H : ObservationAlgebra T) (hg : Growth T) (ht : Includes T)
    (hm : MarkerAlong F T.response) (hf : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hz : ∀ i, T.seed (T.row i) = 0) (hj : JetReading F T) : AnalyticProbe F := by
  have hr := hm.reads hf fun b _ i => ((T.controlled b).1 (T.row i)).trans (hz i)
  exact (isolated H hg ht hr hj).probe hg hm hf hz hj.finite

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse
