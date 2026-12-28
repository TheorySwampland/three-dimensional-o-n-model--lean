module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Secant.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Scale

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Word

/-!
# Magnetic invisibility of a slowly sampled secant

The support of each test may move with the mesh and its magnetic
normalization may use any comparable scale. Translation is applied
at that same scale before invoking the original invisibility.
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

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

namespace Secant

open Construction.Displacement (step step_mem InBox inBox_bounded rate rate_pos)
open QFTInfra.LatticeMaximalCorrelation (shift incr shift_zero shift_shift)

variable {r k : ℕ} {B R v : ℝ}

variable {J : ℕ} {d : ℝ}

theorem translated_band {y : Config 2 m} (hy : y ∈ band m J) (hJ : 1 ≤ J)
    {w : Point 2} (hw : (J : ℝ) * ‖w‖ ≤ 1 / 4) :
    (fun i => y i - w) ∈ band m (2*J) := by
  let z := fun i => y i - w
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hw' := (le_mul_of_one_le_left (norm_nonneg w) hj).trans hw
  have he (i : Fin (m+1)) : dist (withCenter y i) (withCenter z i) ≤ ‖w‖ := by
    cases i using Fin.cases
    · simp [withCenter]
    · simp [withCenter, z]
  constructor
  · rw [Nat.cast_mul, Nat.cast_ofNat]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_le_pi_norm _ _).trans hy.1)
      hw').trans (by linarith))
  intro i j hij
  have ht := (dist_triangle4 (withCenter y i) (withCenter z i)
    (withCenter z j) (withCenter y j)).trans
      (add_le_add (add_le_add (he i) le_rfl) ((dist_comm ..).le.trans (he j)))
  have hj' := (hy.2 i j hij).trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  change 1 ≤ ((2*J : ℕ) : ℝ) * dist (withCenter z i) (withCenter z j)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem translated_reading (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (w : Site) (z : Spacing → Spacing) (a₀ : Spacing)
    (l : Fin m → Fin 2) (x : Fin m → Site) :
    pairing ν (shift w X) (spinWord z a₀ l x) =
      pairing ν X (spinWord z a₀ l (fun i => x i - w)) := by
  have hh := Displacement.shift_mean hν
    (hX.mul (spinWord_bounded z a₀ l (fun i => x i - w))).1 w
  refine Eq.trans ?_ hh
  exact integral_congr_ae (ae_of_all _ fun σ => by
    change shift w X σ * spinWord z a₀ l x σ = shift w X σ *
      ∏ i, (z a₀).val * (σ (w + (x i - w))).val (l i)
    simp [spinWord])

theorem physical_shift (n : ℕ) (hn : 0 < n) (hk : n ≤ J*k)
    (hu : 0 < u) (hu' : (J:ℝ) * (J*u) ≤ 1 / 4) (i : Fin 3) :
    (J:ℝ) * ‖position (mesh k) (⌊u*n⌋₊ • step i)‖ ≤ 1 / 4 := by
  have hk' : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
  rw [Infinity.site_norm, mesh_val hk']
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg J)).trans hu'
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hk')]
  refine (mem_box_norm.mp (step_box i _)).trans ((Nat.floor_le (by positivity)).trans ?_)
  exact (mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ J * (k:ℝ) by exact_mod_cast hk)
    hu.le).trans_eq (by ring)

theorem shift_quiet (hν : IsFreeBoundaryState betaChi ν) {N : ℕ} (hn : 0 < N)
    (hJ : 1 ≤ J) (hu : 0 < u) (hu' : (J:ℝ) * (J*u) ≤ 1 / 4)
    (hX : IsBoundedObservable X) (i : Fin 3)
    (h : Quiet ν (magneticTests z) (2*J) N X d) :
    Quiet ν (magneticTests z) J N (shift (⌊u*N⌋₊ • step i) X) d := by
  intro b hb k hk hk' F hF
  obtain ⟨m, hm, l, x, hx, rfl⟩ := hF
  rw [translated_reading hν hX]
  have hle : J ≤ 2*J := by omega
  refine h (2*J) le_rfl k (hk.trans (Nat.mul_le_mul_right _ hle))
    (hk'.trans (Nat.mul_le_mul_right _ hle)) _ ⟨m, (hm.trans hb).trans hle, l, _, ?_, rfl⟩
  have he (x y : Site) : position (mesh k) (x-y) = position (mesh k) x - position (mesh k) y := by
    funext a
    simp [position, mul_sub]
  simp only [Function.comp_def, he]
  exact translated_band (band_mono hb hx) hJ (physical_shift _ hn hk' hu hu' i)

theorem diff_quiet (hX : IsBoundedObservable X) (i : Fin 3) (a₀ : Spacing)
    (h₁ : Quiet ν (magneticTests z) J k X d)
    (h₂ : Quiet ν (magneticTests z) J k (shift (r • step i) X) d) :
    Quiet ν (magneticTests z) J k (diff a₀ i r X) (|(a₀.val * r)⁻¹| * (d+d)) := by
  apply Quiet.smul
  intro b hb l hl hl' F hF
  have hf : IsBoundedObservable F := by
    obtain ⟨_, _, _, _, _, rfl⟩ := hF
    exact spinWord_bounded ..
  have hy : IsBoundedObservable (shift (r • step i) X) := hX.translate _
  rw [incr, sub_eq_add_neg, ← neg_one_smul ℝ X,
    pairing_add ν hy (hX.smul _) hf, pairing_smul]
  refine (abs_add_le _ _).trans (add_le_add (h₂ b hb l hl hl' F hF) ?_)
  rw [neg_one_mul, abs_neg]
  exact h₁ b hb l hl hl' F hF

theorem fades (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hi : V.Invisible ν (magneticTests z)) (i : Fin 3) :
    Fades ν (magneticTests z) n (family V i) := by
  intro m d hd
  let J := m+1
  have hl : Tendsto (fun u : ℝ => J * (J*u)) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using (h₀.const_mul (J:ℝ)).const_mul (J:ℝ)
  filter_upwards [hl.eventually_le_const (by norm_num : (0:ℝ) < 1/4), self_mem_nhdsWithin]
    with u hu' hu
  have hu₀ : 0 < u := hu
  let e := d*u/4
  have he : 0 < e := by unfold e; positivity
  filter_upwards [hi (2*J) e he, hn.eventually_gt_atTop 0,
    (PointSource.fraction_limit hn hu₀).eventually_const_le (half_lt_self hu₀)]
    with j hj hj' hm
  have hk := shift_quiet hν hj' (by unfold J; omega : 1 ≤ J)
    hu₀ hu' (V.bounded j) i hj
  refine (diff_quiet (V.bounded j) i (mesh (n j))
    (hj.mono (by omega) le_rfl) hk).mono (Nat.le_succ m) ?_
  have hpos := (half_pos hu₀).trans_le hm
  rw [abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
  unfold e
  linarith only [mul_le_mul_of_nonneg_right hm hd.le]

/-- The integer step tends to infinity and its physical length to zero.
The selected observable is the exact secant at all sufficiently fine meshes. -/
def Represents (V U : PointSource n) (i : Fin 3) : Prop :=
  ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
    Tendsto (fun j => (mesh (n j)).val * r j) atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, U.X j = diff (mesh (n j)) i (r j) (V.X j)

theorem exists_secant (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hs : V.Singlet)
    (hi : V.Invisible ν (magneticTests z)) (i : Fin 3) :
    ∃ U : PointSource n, U.Singlet ∧ U.Degree (p+1) ∧ U.Invisible ν (magneticTests z) ∧
      Represents V U i := by
  obtain ⟨B, R, hh⟩ := approximation hν ht hn hd hs i
  have hp (m : ℕ) : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop, m ≤ ⌊t*n j⌋₊ := by
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (fraction_grows hn ht').eventually_ge_atTop _
  obtain ⟨U, m, t, hU, hd', hi', hm, ht', he⟩ :=
    hh.select hν ht hn (fades hν hn hi i) hp
  refine ⟨U, hU, hd', hi', fun j => ⌊t j * n j⌋₊,
    tendsto_atTop_mono' atTop (he.mono fun _ hj => hj.2) hm, ?_, he.mono fun _ hj => hj.1⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht'.mono_right nhdsWithin_le_nhds)
    (.of_forall fun j => mul_nonneg (mesh _).property.le (Nat.cast_nonneg _)) ?_
  filter_upwards [hn.eventually_gt_atTop 0, ht'.eventually self_mem_nhdsWithin] with j hj htj
  exact floor_upper htj hj

end Secant

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
