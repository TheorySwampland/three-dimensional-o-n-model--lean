module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Covariance

/-! Rounded lattice placements use the moving point limits on the same
row subsequence on both sides of the conformal comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical NonGaussian MeasureTheory Filter
open Critical.Interaction (Kernel)
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress (position)
open Stress.Fixed.Construction Stress.Fixed.Gap.Screen
open Stress.Fixed.Construction.Response (mesh mesh_vanishing)
open Stress.Fixed.Gap.Screen.Transport
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ a δ ε : ℝ} {n τ : ℕ → ℕ} {m : ℕ}
    {F : Point 2 → Point 2} {φ : Point 2 → ℝ}

private theorem rounded_moving (h : Row ν z K Δ n) (hp : Placement K F φ) (ha : 0 < a)
    (ht : Tendsto τ atTop atTop) (l : Fin m → Fin 2) {y : Config 2 m}
    (hy : Function.Injective y) (he : ∀ i, y i ∈ region) (x : ℕ → Fin m → Site)
    (hx : Tendsto (fun j => position (mesh (n (τ j))) ∘ x j) atTop (𝓝 y))
    (hr : ∀ j i, position (mesh (n (τ j))) (x j i) ∈ region) :
    Tendsto (fun j => (z (mesh (n (τ j)))).val ^ m *
      |(∏ i, multiplier φ Δ a (n (τ j)) (x j i)) *
        spinMoment ν l (fun i => placed F a (n (τ j)) (x j i)) - spinMoment ν l (x j)|)
      atTop (𝓝 0) := by
  have hz : Vanishing (mesh ∘ n ∘ τ) := mesh_vanishing.comp (h.grows.comp ht)
  have hu (i) : Tendsto (fun j => position (mesh (n (τ j))) (x j i)) atTop (𝓝[region] y i) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mp hx i, .of_forall fun j => hr j i⟩
  have hv (i) : Tendsto (fun j => a • F (position (mesh (n (τ j))) (x j i)))
      atTop (𝓝 (a • F (y i))) :=
    ((hp.continuous (y i) (he i)).tendsto.comp (hu i)).const_smul a
  have hw (i) : Tendsto (fun j => multiplier φ Δ a (n (τ j)) (x j i))
      atTop (𝓝 (a^Δ * φ (y i))) :=
    ((hp.weight (y i) (he i)).tendsto.comp (hu i)).const_mul _
  let X (j : ℕ) (i : Fin m) := placed F a (n (τ j)) (x j i)
  have hX : Tendsto (fun j => position (mesh (n (τ j))) ∘ X j) atTop (𝓝 (fun i => a • F (y i))) := by
    refine tendsto_pi_nhds.mpr fun i => (hv i).congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hz
    rw [dist_comm]
    exact placed_dist _ _ _ _
  have hi : Function.Injective (fun i => a • F (y i)) := fun i j hij =>
    hy (hp.injOn (he i) (he j) (smul_right_injective _ ha.ne' hij))
  have h₁ := h.points l _ hi τ ht X hX
  have h₂ := h.points l y hy τ ht x hx
  have h₃ := tendsto_finsetProd Finset.univ fun i _ => hw i
  have hd := ((h₃.mul h₁).sub h₂).abs
  rw [hp.magnified (Mode.magnetic_conformal h.conformal) ha l hy he,sub_self,abs_zero] at hd
  refine hd.congr fun j => ?_
  change |(∏ i, multiplier φ Δ a (n (τ j)) (x j i)) *
    ((z (mesh (n (τ j)))).val ^ m * spinMoment ν l (X j)) -
    (z (mesh (n (τ j)))).val^m * spinMoment ν l (x j)| = _
  rw [mul_left_comm _ ((z (mesh (n (τ j)))).val ^ m), ← mul_sub, abs_mul,
    abs_of_nonneg (pow_nonneg (z (mesh (n (τ j)))).property.le m)]

private theorem rounded_separated (h : Row ν z K Δ n) (hp : Placement K F φ) (ha : 0 < a)
    (l : Fin m → Fin 2) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x : Fin m → ↥(shell (n j)), Spaced δ x →
      (z (mesh (n j))).val ^ m *
        |(∏ i, multiplier φ Δ a (n j) (x i).val) *
          spinMoment ν l (fun i => placed F a (n j) (x i).val) -
          spinMoment ν l (fun i => (x i).val)| ≤ ε := by
  by_contra! hbad
  have hrow (j : ℕ) : ∃ k, j ≤ k ∧ 0 < n k ∧ ∃ x : Fin m → ↥(shell (n k)), Spaced δ x ∧
      ε < (z (mesh (n k))).val ^ m *
        |(∏ i, multiplier φ Δ a (n k) (x i).val) *
          spinMoment ν l (fun i => placed F a (n k) (x i).val) -
          spinMoment ν l (fun i => (x i).val)| := by
    obtain ⟨k,hk,hj,hn⟩ := (hbad.and_eventually
      ((eventually_ge_atTop j).and (h.grows.eventually (eventually_gt_atTop 0)))).exists
    exact ⟨k,hj,hn,hk⟩
  choose χ hχ hr x hx he using hrow
  let y (j : ℕ) (i : Fin m) := position (mesh (n (χ j))) (x j i).val
  have hmem (j : ℕ) (i : Fin m) : y j i ∈ region := shell_region (hr j) (x j i).property
  have hcpt : IsCompact {v : Config 2 m | ∀ i, v i ∈ region} :=
    isCompact_pi_infinite (s := fun _ : Fin m => region) (fun _ => region_compact)
  obtain ⟨v,hv,ψ,hψ,hl⟩ := hcpt.tendsto_subseq (x := y) hmem
  have hvi : Function.Injective v := by
    intro i j hij
    by_contra hne
    have hb : δ ≤ dist (v i) (v j) :=
      ge_of_tendsto ((tendsto_pi_nhds.mp hl i).dist (tendsto_pi_nhds.mp hl j))
        (.of_forall fun b => physical_apart (hr (ψ b)) (hx (ψ b)) i j hne)
    rw [hij,dist_self] at hb
    exact hδ.not_ge hb
  have ht : Tendsto χ atTop atTop := tendsto_atTop_mono hχ tendsto_id
  have hu := rounded_moving h hp ha (ht.comp hψ.tendsto_atTop) l hvi hv
    (fun j i => (x (ψ j) i).val) hl (fun j i => hmem (ψ j) i)
  obtain ⟨j,hj⟩ := (hu.eventually_lt_const hε).exists
  exact (he (ψ j)).not_ge hj.le

theorem Row.rounded_transport (h : Row ν z K Δ n) (hp : Placement K F φ) :
    ∀ᶠ a : ℝ in atTop, ∃ A : ℕ, Transport ν z n
      (fun j => placed F a (n j)) (fun j => multiplier φ Δ a (n j)) A := by
  obtain ⟨L,hL,hF⟩ := hp.bounds
  obtain ⟨B,hB⟩ := region_compact.exists_bound_of_continuousOn hp.continuous
  obtain ⟨D,hD⟩ := region_compact.exists_bound_of_continuousOn hp.weight
  filter_upwards [eventually_gt_atTop (2*L)] with a ha
  have ha' : 0 < a := (by positivity : 0 < 2*L).trans ha
  obtain ⟨A,hA⟩ := exists_nat_gt (max 1 (max (1+a*B) (max (a^Δ*D) (2+a*L))))
  obtain ⟨h₀,hA⟩ := max_le_iff.mp hA.le
  obtain ⟨h₁,hA⟩ := max_le_iff.mp hA
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp hA
  have ht := h.grows.eventually (eventually_gt_atTop 0)
  refine ⟨A,by exact_mod_cast h₀,?_,?_,?_,?_,?_⟩
  · exact ht.mono fun j hj =>
      placed_injective hj hL ha (fun x hx y hy => (hF x hx y hy).1)
  · exact ht.mono fun j hj => placed_inside hj ha' hB h₁
  · exact ht.mono fun j hj => multiplier_bound hj ha' hD h₂
  · exact ht.mono fun j hj =>
      placed_lipschitz hj ha' (fun x hx y hy => (hF x hx y hy).2) h₃
  · exact fun _ l _ hδ _ hε => rounded_separated h hp ha' l hδ hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
