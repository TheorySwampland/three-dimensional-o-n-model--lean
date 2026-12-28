module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Full.Combined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Full.Support

/-! Identity with the actual unexpanded chain at an active root.
Outside the common compact region the rigid velocity makes each
included coefficient vanish, even after the random phase shift. -/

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

open Response.Root (Scale displacement localPair)
open Response.Local (Region)
open Response.Cell (product)
open Law.Limit (spacing_reciprocal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin

variable {v : Site}

theorem record_eq (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (H : Grid.Marks)
    (hk : 4 ≤ (k:ℝ)) (s : Scale n A h)
    (z : Spacing → Spacing) (u : Response.Test) (v : Site) :
    record ν z W H k (n*h) (depth A h) ⟨h,s.spacing⟩ (mesh n) u v =
      localPair ν W H k n h (depth A h) u v (product z (mesh n) u) := by
  funext t
  let T := Grid.Net.table W ν H k (n*h) (depth A h) t
  let o := position (mesh n) v
  let e := displacement H n t
  have ht := Grid.Net.regular_table W H hν hk s.length (depth A h) t
  have he : ‖e‖ ≤ h := Response.Root.displacement_le H s.positive s.length t
  have hw : Response.Root.root ν (depth A h) (smoothWeight u.stream T h o e) T =
      Response.Root.root ν (depth A h) (Response.Root.exactWeight u.stream T h o e) T :=
    Response.Root.root_congr (fun _ _ _ hi b =>
      weight_eq u.stream ht.center s.spacing s.depth he s.small hi b) ν
  exact congrArg (fun X => ∫ σ, Grid.centered ν X (shiftSpin v σ) *
    product z (mesh n) u σ ∂ν.toMeasure) hw

theorem record_zero (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (H : Grid.Marks)
    (hk : 4 ≤ (k:ℝ)) {ℓ : ℝ} (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (R : Region u) (w : Response.Test) (hw' : w.stream = u.stream)
    (hf : 2 * (a.val*M) ≤ R.radius)
    {b : Spacing} (hb : b.val ≤ a.val)
    (ho : position b v ∉ R.carrier) (t : Grid.Net.Public H) :
    record ν z W H k ℓ M a b w v t = 0 := by
  let T := Grid.Net.table W ν H k ℓ M t
  let o := position b v
  let e := phase b H t
  have ht := Grid.Net.regular_table W H hν hk hℓ M t
  have he : ‖e‖ ≤ a.val := (phase_le b H t).trans hb
  have hw : Response.Root.root ν M (smoothWeight u.stream T a.val o e) T =
      Response.Root.root ν M 0 T := by
    apply Response.Root.root_congr
    intro n _ i hi l
    rw [weight_eq u.stream ht.center a.property hM he (hf.trans R.small) hi l,
      Response.Root.exactWeight]
    have hp (j) := (Response.Root.points_bound ht.center a.property hM he o hi j).trans hf
    simp only [(R.inactive ho hp l).1, mul_zero, Pi.zero_apply]
  have hz : Response.Root.root ν M 0 T = 0 := by
    simpa only [zero_smul] using Response.Root.root_smul ν M 0 T 0
  change (∫ σ, Grid.centered ν (Response.Root.root ν M
    (smoothWeight w.stream T a.val o e) T) (shiftSpin v σ) *
      product z b w σ ∂ν.toMeasure) = 0
  rw [hw',hw,hz]
  simp [Grid.centered]

def reading (ν : Grid.Law) (z : Spacing → Spacing)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (M : ℝ)
    (a : Spacing) (u : Response.Test) (n : ℕ) (v : Site) : ℝ :=
  intensity k a * ∫ t, record ν z W H k n M a (spacing a n) u v t ∂(Grid.Net.law H).toMeasure

theorem small_spacing (a : Spacing) (hn : 0 < n) : (spacing a n).val ≤ a.val := by
  rw [Law.Limit.spacing_val _ hn]
  exact div_le_self a.property.le (by exact_mod_cast hn)

theorem reading_zero (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (H : Grid.Marks)
    (hk : 4 ≤ (k:ℝ)) (hn : 4 ≤ n) (hM : 1 ≤ M)
    (R : Region u) (w : Response.Test) (hw' : w.stream = u.stream)
    (hf : 2 * (a.val*M) ≤ R.radius)
    (ho : position (spacing a n) v ∉ R.carrier) :
    reading ν z W H k M a w n v = 0 := by
  have hl : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have he (t : Grid.Net.Public H) := record_zero (z := z) hν W H hk hl hM R w hw' hf
    (small_spacing a (by omega : 0 < n)) ho t
  simp only [reading, he, integral_zero, mul_zero]

theorem packet (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ)) (hd : 0 < d)
    (s : Scale (d*n) A (Law.Limit.reciprocal d hd).val)
    (z : Spacing → Spacing) (u : Response.Test) (v : Site) :
    let a := Law.Limit.reciprocal d hd
    let b := mesh (d*n)
    let M := depth A a.val
    Integrable (record ν z W H k n M a (spacing a n) u v) (Grid.Net.law H).toMeasure ∧
    b.val^3 * (∫ σ, Response.Root.full ν W H k (d*n) a.val M u v (shiftSpin v σ) *
      product z b u σ ∂ν.toMeasure) =
      (spacing a n).val^3 * reading ν z W H k M a u n v := by
  intro a b M
  have hn : 0 < n := Nat.pos_of_ne_zero fun he => s.positive.ne' (by rw [he, mul_zero])
  have hℓ : ((d*n:ℕ):ℝ) * a.val = (n:ℝ) := by
    change ((d*n:ℕ):ℝ) * (d:ℝ)⁻¹ = _
    rw [Nat.cast_mul]
    field_simp
  have hscale : (k:ℝ)^3 * (((d*n:ℕ):ℝ) * a.val)⁻¹^3 =
      (spacing a n).val^3 * intensity k a := by
    rw [hℓ, Law.Limit.spacing_val _ hn, intensity]
    have ha : 0 < a.val := a.property
    field_simp
  have hbb : spacing a n = b := spacing_reciprocal hd hn
  have hr : record ν z W H k n M a (spacing a n) u v =
      localPair ν W H k (d*n) a.val M u v (product z b u) := by
    have hr₀ : record ν z W H k (((d*n:ℕ):ℝ) * a.val) M a b u v =
        localPair ν W H k (d*n) a.val M u v (product z b u) := record_eq hν W H hk s z u v
    rw [hℓ] at hr₀
    rwa [hbb]
  obtain ⟨hi,he⟩ := s.condition hν W H hk u v (Passage.product_continuous hS z b u)
  rw [← hr] at hi he
  refine ⟨hi, he.trans ?_⟩
  rw [reading, ← mul_assoc, hscale]

open Law.Limit (WeightedPairing spacing_vanishing)
open Scaling.Collision (HasProducts)

theorem total_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ)) (hd : 0 < d)
    (hn : 4 ≤ n) (s : Scale (d*n) A (Law.Limit.reciprocal d hd).val)
    (R : Region u) (hf : 2 * ((Law.Limit.reciprocal d hd).val *
      depth A (Law.Limit.reciprocal d hd).val) ≤ R.radius)
    (hr : 7 * |(Law.Limit.reciprocal d hd).val| ≤ R.margin.radius) (z : Spacing → Spacing) :
    let a := Law.Limit.reciprocal d hd
    let w := smoothed R a.val hr
    Response.Root.total R ν z W H k A a.val (d*n) =
      ∑' v, (spacing a n).val ^ 3 * reading ν z W H k (depth A a.val) a w n v := by
  intro a w
  rw [tsum_eq_sum (s := R.roots (mesh (d*n)))]
  · exact Finset.sum_congr rfl fun v _ => (packet hν hS W H hk hd s z w v).2
  · intro v hv
    have ho : position (spacing a n) v ∉ R.carrier := by
      rw [show spacing a n = mesh (d*n) from spacing_reciprocal hd (by omega)]
      exact mt (R.mem_roots _ _).mpr hv
    exact mul_eq_zero_of_right _
      (reading_zero hν W H hk hn s.depth R w rfl hf ho)

theorem reading_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ)) (hn : 4 ≤ n)
    (hM : 1 ≤ M) (hs : 2 * (a.val*M) ≤ 1/4) (w : Response.Test)
    (hc : Law.Taylor.Smooth w.stream C L)
    (hb : Real.sqrt (∫ σ, product z (spacing a n) w σ ^ 2 ∂ν.toMeasure) ≤ B)
    (v : Site) :
    ‖reading ν z W H k M a w n v‖ ≤ ‖intensity k a‖ * (price W k M a.val C L * B) := by
  rw [reading,norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hl : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := norm_integral_le_of_norm_le_const (μ := (Grid.Net.law H).toMeasure)
    (Eventually.of_forall (record_bound hν hS W H hk hl hM hs w hc
      (small_spacing a (by omega : 0 < n)) hb v))
  rwa [probReal_univ,mul_one] at h

theorem reading_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hp : WeightedPairing ν z μ Δ c m) (hs : StrictMono m)
    (W : Grid.Window) (H : Grid.Marks) (hk : 1 ≤ (k:ℝ)) (hk' : 4 ≤ (k:ℝ))
    (hM : 1 ≤ M) (hw : 2 * (a.val*M) ≤ 1/4)
    (hi : ∀ᶠ j in atTop, ∀ v,
      Integrable (record ν z W H k (m j) M a (spacing a (m j)) u v) (Grid.Net.law H).toMeasure)
    (hm : HasProducts μ) (hc : Law.Taylor.Smooth u.stream C L)
    (hb : ∀ᶠ j in atTop, Real.sqrt (∫ σ, product z (spacing a (m j)) u σ ^ 2
      ∂ν.toMeasure) ≤ B) (v : ℕ → Site) (x : Point 2)
    (hx : Tendsto (fun j => position (spacing a (m j)) (v j)) atTop (𝓝 x)) :
    Tendsto (fun j => reading ν z W H k M a u (m j) (v j)) atTop
      (𝓝 (value (window W c) H k hk M Δ a hm u x)) := by
  rw [value_eq hν hS h _ _ _ _ hM hw]
  unfold reading
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun _ => price W k M a.val C L * B) ?_ ?_ (integrable_const _) ?_)
  · filter_upwards [hi] with j hj using (hj (v j)).aestronglyMeasurable
  · filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop 4),hb] with j hj hj'
    have hn : 4 ≤ (m j:ℝ) := by exact_mod_cast hj
    exact Eventually.of_forall (record_bound hν hS W H hk' hn hM hw u hc
      (small_spacing a (by omega : 0 < m j)) hj' (v j))
  · exact Eventually.of_forall (record_tendsto hp hs W H hk hk' hM a u v x hx)

theorem scaled (hd : 0 < d) (hn : 4 ≤ n)
    (hM : 1 ≤ depth A (Law.Limit.reciprocal d hd).val)
    (hs : 2*((Law.Limit.reciprocal d hd).val *
      depth A (Law.Limit.reciprocal d hd).val) ≤ 1/4) :
    Scale (d*n) A (Law.Limit.reciprocal d hd).val := by
  have hn' : 0 < n := by omega
  refine ⟨Nat.mul_pos hd hn', (Law.Limit.reciprocal d hd).property, ?_,hM,hs⟩
  have he : ((d*n:ℕ):ℝ) * (Law.Limit.reciprocal d hd).val = (n:ℝ) := by
    change ((d*n:ℕ):ℝ) * (d:ℝ)⁻¹ = _
    rw [Nat.cast_mul]
    field_simp
  rw [he]
  exact_mod_cast hn

theorem total_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hp : WeightedPairing ν z μ Δ c m) (hs : StrictMono m)
    (W : Grid.Window) (H : Grid.Marks) (hk : 1 ≤ (k:ℝ)) (hk' : 4 ≤ (k:ℝ))
    (hd : 0 < d) (hM : 1 ≤ depth A (Law.Limit.reciprocal d hd).val)
    (R : Region u) (hf : 2 * ((Law.Limit.reciprocal d hd).val *
      depth A (Law.Limit.reciprocal d hd).val) ≤ R.radius)
    (hr : 7 * |(Law.Limit.reciprocal d hd).val| ≤ R.margin.radius) (hm : HasProducts μ) :
    let a := Law.Limit.reciprocal d hd
    let w := smoothed R a.val hr
    Tendsto (fun j => Response.Root.total R ν z W H k A a.val (d*m j)) atTop
      (𝓝 (∫ x in R.carrier,
        value (window W c) H k hk (depth A a.val) Δ a hm w x)) := by
  intro a w
  let M := depth A a.val
  obtain ⟨C,L,hc⟩ := Law.Taylor.smooth w.compact_stream
  obtain ⟨B,_,hb⟩ := Passage.product_bound hν hS h.convergence w
  have hℓ := hs.tendsto_atTop.eventually (eventually_ge_atTop 4)
  have hi : StrictMono (fun j => d*m j) := fun _ _ hij => Nat.mul_lt_mul_of_pos_left (hs hij) hd
  have hb' : ∀ᶠ j in atTop, Real.sqrt (∫ σ, product z (spacing a (m j)) w σ ^ 2
      ∂ν.toMeasure) ≤ B := by
    filter_upwards [hi.tendsto_atTop.eventually hb,hℓ] with j hj hj'
    rwa [show spacing a (m j) = mesh (d*m j) from spacing_reciprocal hd (by omega)]
  have hv : Vanishing (fun j => spacing a (m j)) :=
    (show Tendsto (fun n => (spacing a n).val) atTop (𝓝 0) from spacing_vanishing a).comp
      hs.tendsto_atTop
  have ht : 2 * (a.val*M) ≤ 1/4 := hf.trans R.small
  have hg : ∀ᶠ j in atTop, ∀ v,
      Integrable (record ν z W H k (m j) M a (spacing a (m j)) w v) (Grid.Net.law H).toMeasure := by
    filter_upwards [hℓ] with j hj v
    exact (packet hν hS W H hk' hd (scaled hd hj hM ht) z w v).1
  let F (j : ℕ) := reading ν z W H k M a w (m j)
  let G := value (window W c) H k hk M Δ a hm w
  refine (Quadrature.limit hv R.apart.compact
    (C := ‖intensity k a‖ * (price W k M a.val C L * B)) F G ?_ ?_ ?_).congr' ?_
  · filter_upwards [hℓ] with j hj v ho
    exact reading_zero (z := z) hν W H hk' hj hM R w rfl hf ho
  · filter_upwards [hℓ,hb'] with j hj hj' v
    exact reading_bound hν hS W H hk' hj hM ht w hc hj' v
  · intro x
    exact reading_tendsto hν hS h hp hs W H hk hk' hM ht hg hm hc hb'
      _ x (Quadrature.position_tendsto hv x)
  · filter_upwards [hℓ] with j hj
    exact (total_eq hν hS W H hk' hd hj (scaled hd hj hM ht) R hf hr z).symm

end Full

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
