module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactMove
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Corridor
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! The current tested by a curl and a second current factorize from every product of
fields whose supports do not meet the curl. For tests near given points the two
currents either are separated or lie on a line which avoids the other points. The
general case follows by multilinearity and a partition of the supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System

open QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} (S : System 𝒜 κ c m) {n : ℕ}

/-- The insertion of one component of a joint test. -/
def slot (a : Option (Fin 3)) : RealTest →ₗ[ℝ] Test :=
  LinearMap.single ℝ (fun _ : Option (Fin 3) => RealTest) a

/-- The connected mean of two currents as a multilinear form in all scalar tests. -/
def connected (i j : Fin 3) (a : Fin n → Option (Fin 3)) :
    (Fin (n+2) → RealTest) →ₘₗ[ℝ] ℝ :=
  S.form (Fin.cons (curlSlot i) (Fin.cons (cur ∘ₗ component j) fun l => slot (a l))) -
    κ • LinearMap.uncurryLeft (M := fun _ : Fin (n+2) => RealTest)
      ((multilinearCurryLeftEquiv (RingHom.id ℝ) (fun _ : Fin (n+1) => RealTest) ℝ).symm.toLinearMap ∘ₗ
        (dotForm.compl₁₂ (curlLinear ∘ₗ component i) (component j)).compr₂
          (LinearMap.toSpanSingleton ℝ _ (S.form fun l => slot (a l))))

theorem connected_apply (i j : Fin 3) (a : Fin n → Option (Fin 3)) (f : Fin (n+2) → RealTest) :
    S.connected i j a f = S.currentForm (∏ l, S.field (slot (a l) (f l.succ.succ))) i j
      (f 0) (f 1) := by
  have h : S.connected i j a f =
      S.mean (∏ l : Fin (n+2), S.field ((Fin.cons (curlSlot i)
        (Fin.cons (cur ∘ₗ component j) fun l => slot (a l)) :
          Fin (n+2) → RealTest →ₗ[ℝ] Test) l (f l))) -
      κ * (dot (curl (Pi.single i (f 0))) (Pi.single j (f 1)) *
        S.mean (∏ l, S.field (slot (a l) (f l.succ.succ)))) := rfl
  rw [h, Fin.prod_univ_succ, Fin.prod_univ_succ, currentForm_apply, ← mul_assoc, ← mul_assoc,
    mul_right_comm κ]
  rfl

/-- The connected mean vanishes near every configuration in which the curl does not
meet the distant fields. -/
theorem connected_localZero (i j : Fin 3) (a : Fin n → Option (Fin 3)) {x : Config 2 (n+2)}
    (hx : ∀ l : Fin n, x 0 ≠ x l.succ.succ) : LocalZero (S.connected i j a) x := by
  have hsub {f : Fin (n+2) → RealTest} {δ : ℝ} (hn : ∀ k y, f k y ≠ 0 → dist y (x k) < δ) (k) :
      tsupport (⇑(f k)) ⊆ Metric.closedBall (x k) δ :=
    closure_minimal (fun y hy => (hn k y hy).le) Metric.isClosed_closedBall
  have hslot (l : Fin n) := isSlot_single (a l)
  by_cases hm : ∃ l : Fin n, x 1 = x l.succ.succ
  · obtain ⟨l₀,hl₀⟩ := hm
    have hne (k : Fin (n+2)) (hk : k ≠ 0) : x 0 ≠ x k := by
      obtain ⟨k,rfl⟩ := Fin.exists_succ_eq.mpr hk
      refine Fin.cases ?_ (fun l => hx l) k
      change x 0 ≠ x 1
      rw [hl₀]
      exact hx l₀
    have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ k : Fin (n+2), k ≠ 0 → 2 * δ < dist (x 0) (x k) := by
      have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k : Fin (n+2), k ≠ 0 → 2 * δ < dist (x 0) (x k) := by
        refine Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr fun hk => ?_
        have hc : Filter.Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] 0) (𝓝 0) := by
          have h1 : Continuous fun δ : ℝ => 2 * δ := by fun_prop
          simpa only [mul_zero] using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
        exact hc.eventually (gt_mem_nhds (dist_pos.mpr (hne k hk)))
      have h0 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
      exact (h0.and h).exists
    obtain ⟨δ,hδ,hd⟩ := hδ
    refine ⟨δ,hδ,fun f hf hn => ?_⟩
    have hdis (k : Fin (n+2)) (hk : k ≠ 0) : Disjoint (tsupport (⇑(f 0))) (tsupport (⇑(f k))) := by
      refine (Metric.closedBall_disjoint_closedBall ?_).mono (hsub hn 0) (hsub hn k)
      rw [← two_mul]
      exact hd k hk
    rw [connected_apply]
    have hv (l : Fin n) : Compact (slot (a l) (f l.succ.succ)) := (hslot l).compact (hf _)
    have hW (l : Fin n) (b) : Disjoint (tsupport (⇑(f 0)))
        (tsupport (⇑(slot (a l) (f l.succ.succ) b))) :=
      (hdis _ (Fin.succ_ne_zero _)).mono_right ((hslot l).tsupport_subset _ b)
    rw [currentForm_apply, S.separated_pair (compact_single i (hf 0))
      (compact_cur (compact_single j (hf 1))) hv ?_
      (fun l b k => (hW l b).mono_left (tsupport_vector_single i k _)), dot_zero_of_disjoint,
      mul_zero, sub_zero]
    · intro k y
      by_contra h0
      exact Set.disjoint_left.mp (hdis 1 (by simp))
        ((isSlot_curl i).tsupport_subset (f 0) (some k) (subset_tsupport _ (left_ne_zero_of_mul h0)))
        (tsupport_vector_single j k _ (subset_tsupport _ (right_ne_zero_of_mul h0)))
    · intro b k
      refine (hdis 1 (by simp)).mono (tsupport_vector_single i k _) ?_
      cases b with
      | none => exact closure_mono fun y hy => (hy rfl).elim
      | some b => exact tsupport_vector_single j b _
  · have hx' : ∀ k : Fin (n+2), k ≠ 0 → k ≠ 1 → x 0 ≠ x k ∧ x 1 ≠ x k := by
      intro k h0 h1
      obtain ⟨k,rfl⟩ := Fin.exists_succ_eq.mpr h0
      have h2 : k ≠ 0 := fun h => h1 (by rw [h]; rfl)
      obtain ⟨l,rfl⟩ := Fin.exists_succ_eq.mpr h2
      exact ⟨hx l,fun h => hm ⟨l,h⟩⟩
    obtain ⟨δ,hδ,H⟩ := exists_corridor_radius x 0 1 hx'
    refine ⟨δ,hδ,fun f hf hn => ?_⟩
    obtain ⟨z,hz,hs⟩ := H f hn
    rw [connected_apply]
    refine S.currentForm_zero (fun l => (hslot l).compact (hf l.succ.succ))
      (isOpen_corridor 0 1 f) (fun l b => Set.disjoint_left.mpr fun y hy hy' => ?_)
      i j (hf 0) (hf 1) hz hs
    exact hy l.succ.succ (Fin.succ_ne_zero _) (fun h => Fin.succ_ne_zero l (Fin.succ_injective _ h))
      ((hslot l).tsupport_subset _ b hy')

/-- Scalar components of the factorization. -/
theorem currentForm_slots (i j : Fin 3) (a : Fin n → Option (Fin 3)) {f g : RealTest}
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) {p : Fin n → RealTest}
    (hp : ∀ l, HasCompactSupport (⇑(p l)))
    (hd : ∀ l, Disjoint (tsupport (⇑f)) (tsupport (⇑(p l)))) :
    S.currentForm (∏ l, S.field (Pi.single (a l) (p l))) i j f g = 0 := by
  have h := eq_zero_of_localZero (S.connected i j a) (Fin.cons f (Fin.cons g p))
    (Fin.cases hf (Fin.cases hg hp)) fun x hx => S.connected_localZero i j a fun l he =>
      Set.disjoint_left.mp (hd l) (hx 0) (he ▸ hx l.succ.succ)
  rwa [connected_apply] at h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System
end
