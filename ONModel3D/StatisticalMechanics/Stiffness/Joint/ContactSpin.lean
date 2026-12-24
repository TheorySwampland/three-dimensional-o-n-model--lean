module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Separated
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactBound
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactCutoff

/-! A spin field has no contact term with the current tested by a curl. The mean
with a fixed product of distant fields is a local form of order zero, because the
spin gains one power of the radius. It annihilates gradients in the first slot, so
it vanishes. The part of the spin test away from the curl is separated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase (negativeLaplace)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick
open QuantumFieldTheory.SpinField.Critical (RealTest)

theorem compact_of_ball {f : RealTest} {x : Point 2} {r : ℝ} (hf : ∀ y, r < ‖y - x‖ → f y = 0) :
    HasCompactSupport (⇑f) :=
  HasCompactSupport.intro (isCompact_closedBall x r) fun y hy => hf y (by
    rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at hy)

theorem tsupport_vector_single (i j : Fin 3) (f : RealTest) :
    tsupport (⇑((Pi.single i f : Fin 3 → RealTest) j)) ⊆ tsupport (⇑f) := by
  by_cases h : j = i
  · subst h
    simp
  · rw [Pi.single_eq_of_ne h]
    refine closure_mono fun y hy => (hy rfl).elim

theorem sqrt_mul_sqrt_le {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a * b ≤ c^2) :
    Real.sqrt a * Real.sqrt b ≤ c := by
  rw [← Real.sqrt_mul ha]
  exact Real.sqrt_le_iff.mpr ⟨hc,h⟩

theorem cur_curl_eq_sum (h : Fin 3 → RealTest) : cur (curl h) = ∑ j, curlSlot j (h j) := by
  change (cur ∘ₗ curlLinear) h = _
  conv_lhs => rw [← Finset.univ_sum_single h]
  rw [map_sum]
  rfl

theorem sum_curlSlot_derivative (g : RealTest) : ∑ i, curlSlot i (axisDerivative i g) = 0 := by
  rw [← cur_curl_eq_sum fun i => axisDerivative i g]
  exact (congrArg cur (curl_grad g)).trans (map_zero cur)

/-- The part of a test removed by a cutoff is supported away from its unit set. -/
theorem IsCutoff.disjoint_sub {ζ : RealTest} {V U : Set (Point 2)} (h : IsCutoff ζ V U)
    (f : RealTest) : Disjoint V (tsupport (⇑(f - testMul ζ f))) := by
  have h2 : tsupport (⇑(f - testMul ζ f)) ⊆ Vᶜ := by
    refine closure_minimal (fun x hx hv => hx ?_) h.isOpen.isClosed_compl
    rw [sub_apply, testMul_apply, h.one x hv, one_mul, sub_self]
  exact Set.disjoint_left.mpr fun x hx hs => h2 hs hx

namespace System

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} (S : System 𝒜 κ c m) {n : ℕ}

/-- Two currents or spins against distant fields, first slot isolated. -/
theorem separated_pair {h : Fin 3 → RealTest} (hh : Compact h) {u : Test} (hu : Compact u)
    {v : Fin n → Test} (hv : ∀ i, Compact (v i))
    (h1 : ∀ a j, Disjoint (tsupport (⇑(h j))) (tsupport (⇑(u a))))
    (h2 : ∀ i a j, Disjoint (tsupport (⇑(h j))) (tsupport (⇑(v i a)))) :
    S.mean (S.field (cur (curl h)) * S.field u * ∏ i, S.field (v i)) = 0 := by
  have h3 := S.separated hh (Fin.cons u v : Fin (n+1) → Test) (Fin.cases hu hv)
    (Fin.cases h1 h2)
  rwa [Fin.prod_univ_succ, ← mul_assoc] at h3

theorem spin_localForm (i : Fin 3) {v : Fin n → Test} (hv : ∀ i, Compact (v i))
    {U : Set (Point 2)} (hU : ∀ i a, Disjoint U (tsupport (⇑(v i a)))) :
    LocalForm (S.pairMean (curlSlot i) spin (∏ i, S.field (v i))) U where
  separated f g hf hg hfu _ hd :=
    S.separated_pair (compact_single i hf) (compact_spin hg) hv
      (fun a j => hd.mono (tsupport_vector_single i j f) ((isSlot_single none).tsupport_subset g a))
      fun k a j => (hU k a).mono_left ((tsupport_vector_single i j f).trans hfu)
  bound := by
    obtain ⟨D,hD,H⟩ := S.exists_spin_pair (∏ i, S.field (v i))
    refine ⟨D * 6,by positivity,fun x r M L hr hM hL f g h1 h2 h3 h4 => ?_⟩
    have h5 := H (curl (Pi.single i f)) (compact_curl (compact_single i (compact_of_ball h3)))
      x r L hr hL g h2 h4
    refine h5.trans ?_
    rw [mul_assoc, mul_assoc D, mul_assoc D, mul_assoc D]
    refine mul_le_mul_of_nonneg_left ?_ hD.le
    refine sqrt_mul_sqrt_le (dot_self_nonneg _) (by positivity) ?_
    refine (mul_le_mul_of_nonneg_right (dot_curl_le hr i h1 h3) (by positivity)).trans ?_
    have h6 : 0 ≤ (r^5 * M * L)^2 := sq_nonneg _
    nlinarith only [h6]

/-- No contact between the current tested by a curl and the spin. -/
theorem spin_contact {h : Fin 3 → RealTest} (hh : Compact h) {f : RealTest}
    (hf : HasCompactSupport (⇑f)) {v : Fin n → Test} (hv : ∀ i, Compact (v i))
    (hd : ∀ i a j, Disjoint (tsupport (⇑(h j))) (tsupport (⇑(v i a)))) :
    S.mean (S.field (cur (curl h)) * S.field (spin f) * ∏ i, S.field (v i)) = 0 := by
  let U : Set (Point 2) := ⋂ i, ⋂ a, (tsupport (⇑(v i a)))ᶜ
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun a =>
    (isClosed_tsupport _).isOpen_compl
  have hUd (i a) : Disjoint U (tsupport (⇑(v i a))) := Set.disjoint_left.mpr fun x hx =>
    Set.mem_iInter.mp (Set.mem_iInter.mp hx i) a
  have hK : IsCompact (⋃ j, tsupport (⇑(h j))) := isCompact_iUnion fun j => (hh j).isCompact
  have hKU : (⋃ j, tsupport (⇑(h j))) ⊆ U := Set.iUnion_subset fun j x hx =>
    Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun a => Set.disjoint_left.mp (hd i a j) hx
  obtain ⟨V,ζ,hkv,hζ⟩ := exists_cutoff hU hK hKU
  have hj (j) : tsupport (⇑(h j)) ⊆ V := (Set.subset_iUnion _ j).trans hkv
  have h1 : S.mean (S.field (cur (curl h)) * S.field (spin (testMul ζ f)) *
      ∏ i, S.field (v i)) = 0 := by
    rw [cur_curl_eq_sum, map_sum, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    refine eq_zero_of_gradient (T := fun i => S.pairMean (curlSlot i) spin (∏ i, S.field (v i)))
      hU (fun i => S.spin_localForm i hv hUd) (fun g ψ => ?_) j (hh j)
      (hasCompactSupport_testMul_left hζ.compact f) ((hj j).trans hζ.subset_open)
      ((tsupport_testMul_left _ _).trans hζ.subset)
    simp only [pairMean_apply]
    rw [← map_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, sum_curlSlot_derivative]
    simp
  have h2 : HasCompactSupport (⇑(f - testMul ζ f)) :=
    hf.sub (hasCompactSupport_testMul_left hζ.compact f)
  have h3 := S.separated_pair hh (compact_spin h2) hv (fun a j =>
    (hζ.disjoint_sub f).mono (hj j) ((isSlot_single none).tsupport_subset _ a)) hd
  rw [map_sub, map_sub, mul_sub, sub_mul, map_sub, h1, sub_zero] at h3
  exact h3

end System

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
