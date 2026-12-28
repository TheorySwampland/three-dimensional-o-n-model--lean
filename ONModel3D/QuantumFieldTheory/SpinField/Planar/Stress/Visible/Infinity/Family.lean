module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Family.Bound

/-! # Exterior fluxes for finite families of unidentified local sources -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open QFTInfra.LatticeMaximalCorrelation (shift)
open Shell.Visitor (Schedule physical)
open Visitor (field unitShell)
open Construction.Mesh.Grid (centered)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {m : ℕ} {n : ℕ → ℕ} {Y : Fin m → PointSource n} {y : Config 2 m}
    {R : ℕ → ℕ+} {Δ B C : ℝ} {F : Tensor → Point 2 → ℝ}

/-- The estimate is uniform for arbitrary symmetric polarizations in a
bounded set. No symmetry assumption on the unknown spectator sources is
needed. -/
theorem family_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hd : ∀ i, ∃ p : ℝ, (Y i).Degree p) (hy : Function.Injective y)
    (hf : Sampled ν hn hs Y y F) {E : ℝ} (hE : 0 < E) :
    ∃ q M : ℝ, 1 < q ∧ 0 < M ∧ ∀ᶠ r in atTop,
      ∀ u ∈ unitShell, ∀ A : Tensor, A.IsSymm → (∀ i j, |A i j| ≤ E) →
      |F A (r • u)| ≤ M * r ^ (-q) * r ^ (-(3:ℝ)) := by
  obtain ⟨q,L,k,hq,hL,hk,hg⟩ := gain hν ht
  obtain ⟨D,hD,hc⟩ := Compact.productControl hν ht
  have hp := spectators_priced ht hn hd hy
  obtain ⟨U,hU,hv⟩ := remote_reduced hc hD hn hq hL hk hg hp
  have hX : ∀ᶠ j in atTop, IsBoundedObservable (spectators Y y j) := by
    obtain ⟨_,_,_,_,h'⟩ := hp
    exact h'.mono fun _ h => h.1
  have hC := hs.positive
  refine ⟨q,D^2 * U * E * (2*C) * (64:ℝ)^q * (64:ℝ)^(3:ℝ),hq,by positivity,?_⟩
  have ht' : Tendsto (fun r : ℝ => r/64) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [ht'.eventually hv,eventually_gt_atTop (0:ℝ),
    eventually_all.mpr (fun i => eventually_gt_atTop (radius (y i)))] with r hR hr hlarge
  intro u hu A hA hb
  have hx (i) : r • u ≠ y i := by
    intro he
    have ha : r ≤ radius (r • u) := by
      rw [Geometry.radius_smul hr.le]
      exact le_mul_of_one_le_right hr.le hu.1
    rw [he] at ha
    exact (hlarge i).not_ge ha
  have hl : Tendsto (fun j => position (mesh (n j)) (meshSite (n j - 1) (r • u)))
      atTop (𝓝 (r • u)) :=
    ((tendsto_meshSite (r • u)).comp (tendsto_sub_atTop_nat 1)).comp hn
  refine le_of_tendsto (hf.pairing hn hs hA hx _ hl).abs ?_
  filter_upwards [scheduled_estimate hν hn hs hc hR hX hr hu hA hE hb] with j hj
  refine hj.trans_eq ?_
  rw [Real.div_rpow hr.le (by norm_num : (0:ℝ) ≤ 64),
    Real.div_rpow hr.le (by norm_num : (0:ℝ) ≤ 64),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 64),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 64)]
  simp only [div_inv_eq_mul]
  ring

/-- This includes the powers for translations, rotations, dilations and
special conformal transformations. -/
theorem family (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hd : ∀ i, ∃ p : ℝ, (Y i).Degree p) (hy : Function.Injective y)
    (hf : Sampled ν hn hs Y y F) {k : ℕ} (hk : k ≤ 2)
    {A : Point 2 → Tensor} (hA : ∀ u ∈ unitShell, (A u).IsSymm)
    (hb : ∃ D : ℝ, ∀ u ∈ unitShell, ∀ i j, |A u i j| ≤ D) :
    Tendsto (fun r : ℝ => r^(2+k) * ∫ u in unitShell, F (A u) (r • u)) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := hb
  obtain ⟨q,M,hq,_,h⟩ := family_bound hν ht hn hs hd hy hf (show 0 < |D|+1 by positivity)
  have hp : 0 < q + 3 - ((2+k:ℕ):ℝ) := by
    have h' : ((2+k:ℕ):ℝ) ≤ 4 := by exact_mod_cast (show 2+k ≤ 4 by omega)
    linarith
  have hv := (tendsto_rpow_neg_atTop hp).const_mul (M * volume.real unitShell)
  rw [mul_zero] at hv
  apply squeeze_zero_norm' _ hv
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with r h' hr
  have hi := norm_setIntegral_le_of_norm_le_const (f := fun u => F (A u) (r • u))
    (μ := volume) Visitor.compact_unitShell.measure_lt_top
    (fun u hu => (Real.norm_eq_abs _).trans_le (h' u hu _ (hA u hu)
      (fun i j => (hD u hu i j).trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one)))))
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (pow_pos hr _)]
  refine (mul_le_mul_of_nonneg_left hi (pow_pos hr _).le).trans_eq ?_
  rw [show -(q + 3 - ((2+k:ℕ):ℝ)) = ((2+k:ℕ):ℝ) + -q + -(3:ℝ) by ring,
    Real.rpow_add hr,Real.rpow_add hr,Real.rpow_natCast]
  ring

theorem family_special (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hd : ∀ i, ∃ p : ℝ, (Y i).Degree p) (hy : Function.Injective y)
    (hf : Sampled ν hn hs Y y F) (b : Point 2) :
    Tendsto (fun r : ℝ => r^4 * ∫ u in unitShell, F (strain (field b) u) (r • u))
      atTop (𝓝 0) := by
  obtain ⟨D,_,hD⟩ := Visitor.strain_entry_bound
  exact family hν ht hn hs hd hy hf (k := 2) le_rfl (A := strain (field b))
    (fun _ _ => strain_symm ..) ⟨D * ‖b‖,fun u _ => hD b u⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
