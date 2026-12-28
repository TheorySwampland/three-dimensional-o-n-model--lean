module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Grid

/-! Transfer from the noise and hidden-field average to the public
mark average, at a single fixed physical mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

namespace Passage

open Scaling Fixed Fixed.Construction Fixed.Construction.Mesh
open QFTInfra.WightmanAxiom (JointDistribution)
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin
open Response (mesh velocity)
open Response.Cell (product)
open Response.Smoothing (pair_zero pair_continuous read read_moment read_continuous)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ c : ℝ} {m : ℕ → ℕ}
    {W : Grid.Window} {H : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {B C M A : ℝ} {X Y : Observable} {u : Response.Test}

open Law.Limit (discrete ordinary spacing reciprocal Pairing)
open Law.Sensor (table intensity measurement)
open Response.Root (entry weights)
variable {ℓ : ℝ} {a b : Spacing} {v : Site}

open Law.Limit (window)
open Scaling.Collision (HasProducts)

def limitValue (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (M Δ : ℝ) (a : Spacing) (hm : HasProducts μ) (u : Response.Test) (x : Point 2) : ℝ :=
  ⟪measurement W H k hk M Δ a x μ u.stream 0,Net.probe hm u.left u.right 0⟫

theorem probe_ae (hm : HasProducts μ) (u : Response.Test) :
    ∀ᵐ ω ∂μ.toMeasure, Net.probe hm u.left u.right 0 ω =
      ω (componentTest 0 u.left) * ω (componentTest 0 u.right) := by
  filter_upwards [Law.product_ae hm ![componentTest 0 u.left,componentTest 0 u.right]]
    with ω hω
  simpa only [Net.probe, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using! hω

theorem limitValue_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) (hM : 1 ≤ M)
    (a : Spacing) (hm : HasProducts μ) (u : Response.Test) (x : Point 2) :
    limitValue W H k hk M Δ a hm u x = intensity k a *
      ∫ t, ordinary μ M (field u x) (table W H k hk M Δ a x t) u ∂(Grid.Net.law H).toMeasure := by
  let P := (Grid.Net.law H).toMeasure
  have hr := Law.regular hν hS h
  have hd := Law.Sensor.design W H k hk a x hM hr h.reconstruction h.dilation
  obtain ⟨L,hL⟩ := hd.affine_plan (field u x)
  refine (hL.pair hr P (intensity k a) (Net.probe hm u.left u.right 0)).trans ?_
  refine congrArg (intensity k a * ·) (integral_congr_ae (Eventually.of_forall fun t => ?_))
  unfold ordinary
  dsimp only
  refine integral_congr_ae ?_
  filter_upwards [probe_ae hm u] with ω hω
  exact congrArg (_ * ·) hω

def reading (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window) (H : Grid.Marks)
    (k : ℕ) (M : ℝ) (a : Spacing) (u : Response.Test) (n : ℕ) (v : Site) : ℝ :=
  intensity k a * ∫ t, record ν z W H k n M u (spacing a n) v t ∂(Grid.Net.law H).toMeasure

theorem reading_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ)) {n : ℕ} (hn : 4 ≤ (n:ℝ))
    (hM : 1 ≤ M) (hC : 0 < C) (hf : ∀ x i j, |field u x i j| ≤ C)
    (hb : Real.sqrt (∫ σ, product z (spacing a n) u σ ^ 2 ∂ν.toMeasure) ≤ B)
    (v : Site) :
    ‖reading ν z W H k M a u n v‖ ≤ ‖intensity k a‖ * (price W k M C * B) := by
  rw [reading,norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h := norm_integral_le_of_norm_le_const
    (μ := (Grid.Net.law H).toMeasure) (Eventually.of_forall
      (record_bound hν hS W H hk hn hM hC hf hb v))
  rwa [probReal_univ,mul_one] at h

theorem reading_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hp : Pairing ν z μ Δ c m) (hs : StrictMono m)
    (W : Grid.Window) (H : Grid.Marks) (hk : 1 ≤ (k:ℝ)) (hk' : 4 ≤ (k:ℝ))
    (hM : 1 ≤ M) (a : Spacing) (hm : HasProducts μ) (u : Response.Test)
    (hC : 0 < C) (hf : ∀ x i j, |field u x i j| ≤ C)
    (hb : ∀ᶠ j in atTop, Real.sqrt (∫ σ, product z (spacing a (m j)) u σ ^ 2
      ∂ν.toMeasure) ≤ B) (v : ℕ → Site) (x : Point 2)
    (hx : Tendsto (fun j => position (spacing a (m j)) (v j)) atTop (𝓝 x)) :
    Tendsto (fun j => reading ν z W H k M a u (m j) (v j)) atTop
      (𝓝 (limitValue (window W c) H k hk M Δ a hm u x)) := by
  rw [limitValue_eq hν hS h _ _ _ _ hM]
  unfold reading
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun _ => price W k M C * B) ?_ ?_ (integrable_const _) ?_)
  · filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop 4)] with j hj
    have hn : 4 ≤ (m j:ℝ) := by exact_mod_cast hj
    exact (record_integral hν hS W H hk' hn hM u z _ _).1.aestronglyMeasurable
  · filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop 4),hb] with j hj hj'
    have hn : 4 ≤ (m j:ℝ) := by exact_mod_cast hj
    exact Eventually.of_forall (record_bound hν hS W H hk' hn hM hC hf hj' _)
  · exact Eventually.of_forall fun t =>
      hp W H k hk hk' M hM a t u v x _ (field u x) hx ((field_continuous u).continuousAt.tendsto.comp hx)

open Law.Limit (spacing_reciprocal spacing_vanishing)

variable {n d : ℕ}

theorem value_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ)) (hd : 0 < d)
    (hn : 4 ≤ n) (hM : 1 ≤ depth A (Law.Limit.reciprocal d hd).val)
    (u : Response.Test) (z : Spacing → Spacing) (v : Site) :
    let a := Law.Limit.reciprocal d hd
    let b := mesh (d*n)
    let Q := physical (Grid.Net.reading W ν H k) (fun _ => a.val) A
    (∫ σ, contraction (field u (position b v)) (Q (d*n) (shiftSpin v σ)) *
      product z b u σ ∂ν.toMeasure) =
      reading ν z W H k (depth A a.val) a u n v := by
  let a := Law.Limit.reciprocal d hd
  let M := depth A a.val
  let b := mesh (d*n)
  have hn' : 0 < n := by omega
  have he : ((d*n:ℕ):ℝ) * a.val = (n:ℝ) := by
    change ((d*n:ℕ):ℝ) * (d:ℝ)⁻¹ = _
    rw [Nat.cast_mul]
    field_simp
  have hl : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr := (record_integral hν hS W H hk hl hM u z b v).2
  change (∫ σ, contraction (field u (position b v))
    (((d*n:ℕ):ℝ)^3 • Grid.Net.reading W ν H k (((d*n:ℕ):ℝ) * a.val) M (shiftSpin v σ)) *
    product z b u σ ∂ν.toMeasure) =
    reading ν z W H k M a u n v
  simp only [he, contraction_smul_right, mul_assoc, integral_const_mul]
  have hbb : spacing a n = b := spacing_reciprocal hd hn'
  rw [hr, reading, hbb]
  change ((d*n:ℕ):ℝ)^3 * ((k:ℝ)^3 * (n:ℝ)⁻¹^3 * _) =
    (k:ℝ)^3 * ((d:ℝ)⁻¹)⁻¹^3 * _
  rw [inv_inv, Nat.cast_mul]
  field_simp
  rfl

theorem reading_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ)) (hd : 0 < d)
    (hn : 4 ≤ n) (hM : 1 ≤ depth A (Law.Limit.reciprocal d hd).val)
    (ho : position (spacing (Law.Limit.reciprocal d hd) n) v ∉ tsupport (field u)) :
    reading ν z W H k (depth A (Law.Limit.reciprocal d hd).val) (Law.Limit.reciprocal d hd) u n v = 0 := by
  rw [spacing_reciprocal hd (by omega : 0 < n)] at ho
  rw [← value_eq hν hS W H hk hd hn hM]
  simp [image_eq_zero_of_notMem_tsupport ho, contraction]

theorem response_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ)) (hd : 0 < d)
    (hn : 4 ≤ n) (hM : 1 ≤ depth A (Law.Limit.reciprocal d hd).val)
    (u : Response.Test) (z : Spacing → Spacing) :
    let a := Law.Limit.reciprocal d hd
    let Q := physical (Grid.Net.reading W ν H k) (fun _ => a.val) A
    Response.Cell.response ν z Q (d*n) u =
    ∑' v, (spacing a n).val^3 * reading ν z W H k (depth A a.val) a u n v := by
  dsimp only [Response.Cell.response]
  rw [spacing_reciprocal hd (by omega : 0 < n)]
  exact tsum_congr fun v => congrArg ((mesh (d*n)).val^3 * ·)
    (value_eq hν hS W H hk hd hn hM u z v)

/-- Take the true lattice limit with a fixed reciprocal report spacing.
The lattice subsequence is the one required by the unit conversion. -/
theorem response_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hp : Pairing ν z μ Δ c m) (hs : StrictMono m)
    (W : Grid.Window) (H : Grid.Marks) (hk : 1 ≤ (k:ℝ)) (hk' : 4 ≤ (k:ℝ))
    (hd : 0 < d) (hM : 1 ≤ depth A (Law.Limit.reciprocal d hd).val)
    (hm : HasProducts μ) (u : Response.Test) :
    let a := Law.Limit.reciprocal d hd
    let Q := physical (Grid.Net.reading W ν H k) (fun _ => a.val) A
    Tendsto (fun j => Response.Cell.response ν z Q (d*m j) u) atTop
      (𝓝 (∫ x in tsupport (field u), limitValue (window W c) H k hk (depth A a.val)
        Δ a hm u x)) := by
  let a := Law.Limit.reciprocal d hd
  let M := depth A a.val
  obtain ⟨C,_,hf⟩ := Law.Taylor.smooth u.compact_stream
  obtain ⟨B,_,hb⟩ := product_bound hν hS h.convergence u
  have hℓ := hs.tendsto_atTop.eventually (eventually_ge_atTop 4)
  have hi : StrictMono (fun j => d*m j) := fun _ _ hij => Nat.mul_lt_mul_of_pos_left (hs hij) hd
  have hb' : ∀ᶠ j in atTop, Real.sqrt (∫ σ, product z (spacing a (m j)) u σ ^ 2
      ∂ν.toMeasure) ≤ B := by
    filter_upwards [hi.tendsto_atTop.eventually hb,hℓ] with j hj hj'
    rwa [show spacing a (m j) = mesh (d*m j) from spacing_reciprocal hd (by omega)]
  have hv : Vanishing (fun j => spacing a (m j)) :=
    (show Tendsto (fun n => (spacing a n).val) atTop (𝓝 0) from spacing_vanishing a).comp
      hs.tendsto_atTop
  have he : IsCompact (tsupport (field u)) :=
    (strain_isWindow (Response.velocity_compact u.compact_stream)).1
  let F (j : ℕ) := reading ν z W H k M a u (m j)
  let G := limitValue (window W c) H k hk M Δ a hm u
  refine (Quadrature.limit hv he (C := ‖intensity k a‖ * (price W k M C * B))
    F G ?_ ?_ ?_).congr' ?_
  · filter_upwards [hℓ] with j hj v ho
    exact reading_zero (u := u) (z := z) hν hS W H hk' hd hj hM ho
  · filter_upwards [hℓ,hb'] with j hj hj' v
    have hn : 4 ≤ (m j:ℝ) := by exact_mod_cast hj
    exact reading_bound (u := u) hν hS W H hk' hn hM hf.positive hf.strain hj' v
  · intro x
    exact reading_tendsto hν hS h hp hs W H hk hk' hM a hm u hf.positive hf.strain hb'
      _ x (Quadrature.position_tendsto hv x)
  · filter_upwards [hℓ] with j hj
    exact (response_eq hν hS W H hk' hd hj hM u z).symm

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
