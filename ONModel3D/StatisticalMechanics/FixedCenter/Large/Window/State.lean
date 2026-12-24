module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Push
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Selection

/-! Uniform selection of the reference state by small fields on large
quotients. The size of the field and of the quotient need no relation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open Filter MeasureTheory PhaseDiagram
open scoped Topology
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState)

variable {N : ℕ+} {β : ℝ} {e : Fin N}

/-- The quotient maps of a covering are eventually injective on a finite set. -/
theorem eventually_injOn (c : Covering) (S : Finset Site) :
    ∀ᶠ n in atTop, Set.InjOn (c.map n) (S : Set Site) := by
  let q : ℕ := 1 + ∑ x ∈ S, ∑ y ∈ S, ∑ l, (x l - y l).natAbs
  filter_upwards [c.fine q (Nat.add_pos_left one_pos _)] with n hn x hx y hy hxy
  have h0 : c.map n (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  funext l
  have hd := hn (x - y) h0 l
  rw [Pi.sub_apply, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hd
  have hle : (x l - y l).natAbs < q := by
    refine Nat.lt_of_le_of_lt ?_ (Nat.lt_add_of_pos_left one_pos)
    exact ((Finset.single_le_sum (f := fun l => (x l - y l).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ l)).trans (Finset.single_le_sum
        (f := fun y => ∑ l, (x l - y l).natAbs) (fun _ _ => Nat.zero_le _) hy)).trans
          (Finset.single_le_sum (f := fun x => ∑ y ∈ S, ∑ l, (x l - y l).natAbs)
            (fun _ _ => Nat.zero_le _) hx)
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd hle))

/-- A continuous reading is close to its reference mean at every small field. -/
theorem exists_field_near (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (c : Covering)
    (e : Fin N) {f : SpinConfiguration N → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀, 0 < s₀ ∧ ∀ᶠ n in atTop, ∀ s, 0 ≤ s → s ≤ s₀ →
      |∫ σ, f σ ∂(fieldState β (c.map n) e s).toMeasure -
        ∫ σ, f σ ∂(isotropicState N β).toMeasure| ≤ ε := by
  have h := Response.tendsto_isotropic (e := e) (l := atTop ×ˢ 𝓝 (0:ℝ))
    (T := fun m : ℕ × ℝ => c.Cell m.1) (p := fun m => c.map m.1) (h := fun m => m.2) hβ hz
    tendsto_snd fun S => tendsto_fst.eventually (eventually_injOn c S)
  let F : BoundedContinuousFunction (SpinConfiguration N) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) F
  have h2 := (Metric.tendsto_nhds.mp h1) ε hε
  rw [eventually_prod_iff] at h2
  obtain ⟨A, hA, B, hB, hAB⟩ := h2
  obtain ⟨s, hs, hsB⟩ := Metric.eventually_nhds_iff.mp hB
  refine ⟨s / 2, half_pos hs, hA.mono fun n hn x hx0 hx => ?_⟩
  have h3 := hAB hn (hsB (y := x) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
    linarith only [hx, hs]))
  rw [Real.dist_eq] at h3
  exact h3.le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
