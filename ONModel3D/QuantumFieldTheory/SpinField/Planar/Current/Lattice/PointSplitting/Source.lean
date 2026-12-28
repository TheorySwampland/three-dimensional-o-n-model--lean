module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Null
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Reflect

/-!
# Local sources with no magnetic limit

A source is a sequence of local observables whose support is small against
the scale at which it is read. If all its limits against separated spins
vanish and its growth stays below the four-arm exponent, then its
predictions vanish at every fixed fraction of the scale.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Construction.ContactGrid (spinWord)
open Stress.Fixed.Construction.Displacement.Report (SingleBox)
open Stress.Fixed.Gap
open Stress.Insertion.Radial.Mirror (reflect integral_reflect)
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p a : ℝ} {n : ℕ → ℕ}
    {V : PointSource n} {H : PointSource.Family}

theorem position_cons (b : Spacing) (s : Site) {m : ℕ} (x : Fin m → Site) :
    position b ∘ (Fin.cons s x : Fin (m + 1) → Site) =
      Fin.cons (position b s) (position b ∘ x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem position_zero (b : Spacing) : position b 0 = 0 := by
  funext i
  simp [position]

/-- The readings of a band of configurations at the scale of the source. -/
theorem quiet_of_profile (hH : V.Profile ν z H)
    (hz : ∀ (m : ℕ) (l : Fin m → Fin 2) (y : Config 2 m),
      Function.Injective (withCenter y) → H m l (withCenter y) = 0)
    (J : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j in atTop, ∀ m ≤ J, ∀ (l : Fin m → Fin 2) (x : Fin m → Site),
      position (mesh (n j)) ∘ x ∈ band m J →
        |pairing ν (V.X j) (spinWord z (mesh (n j)) l x)| ≤ d := by
  have h : ∀ m ∈ Finset.range (J + 1), ∀ᶠ j in atTop, ∀ (l : Fin m → Fin 2) (x : Fin m → Site),
      position (mesh (n j)) ∘ x ∈ band m J →
        |pairing ν (V.X j) (spinWord z (mesh (n j)) l x)| ≤ d := by
    intro m _
    refine eventually_all.mpr fun l => ?_
    have hc : Continuous fun y : Config 2 m => withCenter y :=
      continuous_pi fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using continuous_const
        · simpa using continuous_apply j
    have hu := hH.uniform l [] ((band_compact m J).image hc)
      (by rintro _ ⟨y, hy, rfl⟩; exact band_distinct hy) hd
    filter_upwards [hu] with j hj x hx
    have hp : position (mesh (n j)) ∘ (Fin.cons 0 x : Fin (m + 1) → Site) =
        withCenter (position (mesh (n j)) ∘ x) := by
      rw [position_cons, position_zero]
    have hh := hj (Fin.cons 0 x) (by rw [hp]; exact ⟨_, hx, rfl⟩)
    rw [hp] at hh
    change |V.mixedWord ν z l j (Fin.cons 0 x) - H m l _| < d at hh
    rw [hz m l _ (band_distinct hx), sub_zero, PointSource.mixedWord_zero] at hh
    exact hh.le
  filter_upwards [(eventually_all_finset _).mpr h] with j hj m hm
  exact hj m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

/-- A zero profile leaves no visible reading at any comparable scale. -/
theorem invisible_of_profile (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (hH : V.Profile ν z H)
    (hz : ∀ (m : ℕ) (l : Fin m → Fin 2) (y : Config 2 m),
      Function.Injective (withCenter y) → H m l (withCenter y) = 0) :
    V.Invisible ν (magneticTests z) := by
  intro L d hd
  obtain ⟨C, hC, hc⟩ := bounded_unit_ratio hν hS h (Nat.succ_pos L)
  have hcp := pow_pos (zero_lt_one.trans_le hC) L
  have hL : L ≤ (L + 1) * L := Nat.le_mul_of_pos_left _ (Nat.succ_pos L)
  filter_upwards [hn.eventually hc, hn.eventually (eventually_gt_atTop 0),
    quiet_of_profile hH hz ((L + 1) * L) (div_pos hd hcp)] with j hcj hn' hu
  intro b hb k hk hk' F hF
  obtain ⟨m, hm, l, x, hx, rfl⟩ := hF
  have hk₁ := hk.trans (Nat.mul_le_mul_right _ (Nat.le_succ L))
  have hk₂ := hk'.trans (Nat.mul_le_mul_right _ (Nat.le_succ L))
  have hy := band_change hn' (Nat.succ_pos L) hk₁ hk₂ hx
  have hbd := hu m ((hm.trans hb).trans hL) l x
    (band_mono (Nat.mul_le_mul_left _ hb) hy)
  rw [pairing_change ν z (mesh (n j)), abs_mul, abs_of_pos
    (pow_pos (div_pos (z _).property (z _).property) _)]
  have hm' : ((z (mesh k)).val / (z (mesh (n j))).val) ^ m ≤ C ^ L :=
    (pow_le_pow_left₀ (div_nonneg (z _).property.le (z _).property.le) (hcj k hk₁ hk₂) _).trans
      (pow_le_pow_right₀ hC (hm.trans hb))
  exact (mul_le_mul hm' hbd (abs_nonneg _) hcp.le).trans_eq (mul_div_cancel₀ _ hcp.ne')

/-- Closure of all sectors below the four-arm exponent. -/
theorem vanishes (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hs : SingleBox ν)
    (hc : TailControl ν a) (h4 : Fourth ν a) (ha : 0 < a) (hp : p < a)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hi : V.Invisible ν (magneticTests z)) :
    V.Null := by
  refine fun u hu => h4.prediction_zero ha hp hn hd ?_ hu
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact Low.vacuum_zero hν hS h ht hs hc ha hp hn hd hi hw

/-- The predictions vanish uniformly beyond any fixed fraction of the scale. -/
theorem null_uniform (ht : BoundedTwist) (hn : Tendsto n atTop atTop) (h : V.Null) {u : ℝ}
    (hu : 0 < u) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j in atTop, ∀ k : ℕ, u * n j ≤ k → prediction (V.X j) k ≤ d := by
  obtain ⟨D, hD, hc⟩ := predictionComparison ht
  filter_upwards [(h u hu).eventually_le_const (div_pos hd hD),
    (fraction_grows hn hu).eventually hc, V.support_fraction hu] with j hj hcomp hs k hk
  have hl : ⌊u * n j⌋₊ ≤ k := Nat.floor_le_of_le hk
  exact (hcomp _ (V.bounded j) (dependsOn_box_mono hs (V.support j)) k hl).trans
    ((mul_le_mul_of_nonneg_left hj hD.le).trans_eq (mul_div_cancel₀ _ hD.ne'))

/-- A lattice inversion with a center close to the source makes the
limiting profile odd. -/
theorem odd_of_reflect (hν : IsFreeBoundaryState betaChi ν) (hH : V.Profile ν z H)
    {ζ : ℕ → Site} (hζ : Tendsto (fun j => position (mesh (n j)) (ζ j)) atTop (𝓝 0))
    (hr : ∀ j σ, V.X j (σ ∘ Neg.neg) =
      -V.X j (QFTInfra.Lattice.MaximalCorrelation.translate (ζ j) σ))
    (hm : Vanishing (mesh ∘ n)) {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m}
    (hy : Function.Injective (withCenter y)) :
    H m l (withCenter (-y)) = -H m l (withCenter y) := by
  have hy' : Function.Injective (withCenter (-y)) := by
    have he : withCenter (-y) = Neg.neg ∘ withCenter y := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [he]
    exact neg_injective.comp hy
  let x (j : ℕ) : Fin m → Site := Stencil.site (mesh (n j)) ∘ y
  have hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y) :=
    Stencil.tendsto_config hm (tendsto_const_nhds (x := y))
  have hneg : Tendsto (fun j => position (mesh (n j)) ∘
      (Fin.cons 0 (-x j) : Fin (m + 1) → Site)) atTop (𝓝 (withCenter (-y))) := by
    simp only [position_cons, position_zero]
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · have hk := (tendsto_pi_nhds.mp hx k).neg
      simp only [Fin.cons_succ, Pi.neg_apply]
      refine hk.congr fun j => ?_
      funext e
      simp [position]
  have hpos : Tendsto (fun j => position (mesh (n j)) ∘
      (Fin.cons (ζ j) (x j) : Fin (m + 1) → Site)) atTop (𝓝 (withCenter y)) := by
    simp only [position_cons]
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using hζ
    · simpa using tendsto_pi_nhds.mp hx k
  have h₁ := hH.converges tendsto_id l [] _ _ hy' hneg
  have h₂ := (hH.converges tendsto_id l [] _ _ hy hpos).neg
  simp only [one_mul] at h₁ h₂
  refine tendsto_nhds_unique h₁ (h₂.congr fun j => ?_)
  change -V.mixedWord ν z l j (Fin.cons (ζ j) (x j)) = V.mixedWord ν z l j (Fin.cons 0 (-x j))
  unfold PointSource.mixedWord Transfer.productWord
  have hb := ((V.bounded j).mul (IsBoundedObservable.prod
    (fun (i : Fin m) (σ : SpinConfiguration 2) => (z (mesh (n j))).val * (σ (-x j i)).val (l i))
    fun i => (coordinate_bounded _ _).smul _))
  rw [← integral_neg]
  refine Eq.trans ?_ ((integral_reflect hν hb).trans ?_)
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [reflect, Fin.prod_univ_succ, PointSource.slots, Fin.cons_zero, Fin.cons_succ,
      Transfer.magnetic]
    rw [hr, neg_mul]
    congr 1
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i _ => ?_)
    change (z (mesh (n j))).val * (σ (x j i + 0)).val (l i) =
      (z (mesh (n j))).val * (σ (- -x j i)).val (l i)
    rw [add_zero, neg_neg]
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [Fin.prod_univ_succ, PointSource.slots, Fin.cons_zero, Fin.cons_succ,
      Transfer.magnetic]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ => ?_)
    · refine congrArg (V.X j) (funext fun s => ?_)
      exact congrArg σ (zero_add s).symm
    · change _ = (z (mesh (n j))).val * (σ (-x j i + 0)).val (l i)
      rw [add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
