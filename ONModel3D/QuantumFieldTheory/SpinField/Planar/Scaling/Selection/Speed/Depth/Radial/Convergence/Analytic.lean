module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Convergence.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Power

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Convergence

open Asymptotics Filter
open scoped Topology

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {Y : ℕ → X} {Q : X} {Z : ℕ → E} {z : E}
    {u w ε H : ℕ → ℝ} {δ c C : ℝ}

open UniqueCFT.Rigidity

private theorem allowance (hu : ∀ n, 0 < u n) (ht : Tendsto u atTop (𝓝 0))
    (hs : Summable (fun n => u n ^ 2)) (hδ : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ (∀ n, ε n ≤ 1) ∧
      Summable (fun n => ε n ^ δ) ∧ ∀ᶠ n in atTop, ε n = u n ^ k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/δ)
  have hk' : 0 < k := Nat.cast_pos.mp ((div_pos two_pos hδ).trans hk)
  let v (n : ℕ) := min (u n) 1
  have hpos (n : ℕ) : 0 < v n := lt_min (hu n) zero_lt_one
  have hle (n : ℕ) : v n ≤ 1 := min_le_right _ _
  refine ⟨k,hk',fun n => v n ^ k,fun n => pow_nonneg (hpos n).le _,
    fun n => pow_le_one₀ (hpos n).le (hle n),?_,?_⟩
  · refine Summable.of_nonneg_of_le
      (fun n => Real.rpow_nonneg (pow_nonneg (hpos n).le k) δ) (fun n => ?_) hs
    have hh : 2 ≤ (k:ℝ) * δ := ((div_lt_iff₀ hδ).mp hk).le
    rw [← Real.rpow_natCast_mul (hpos n).le]
    apply (Real.rpow_le_rpow_of_exponent_ge (hpos n) (hle n) hh).trans
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ (hpos n).le (min_le_left _ _) _
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact congrArg (fun x : ℝ => x^k) (min_eq_left hn.le)

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {G : B → B →L[ℝ] B →L[ℝ] ℝ} {f : B → B}

/-- Choose the order of the additive allowance after fixing the
analytic potential. The record can use a different resolution at
each order, with the same law and the same coarse cost. -/
theorem analytic (hu : ∀ n, 0 < u n) (ht : Tendsto u atTop (𝓝 0))
    (hs : Summable (fun n => u n ^ 2)) (h : Relative G f) (hf : AnalyticAt ℝ f 0)
    (hstart : ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ Tendsto (Y ∘ a) atTop (𝓝 Q))
    (hchart : ∀ k : ℕ, 0 < k →
      let l := atTop ⊓ comap Y (𝓝 Q)
      ∃ (Z : ℕ → E) (z : E) (w : ℕ → ℝ) (x : ℕ → B), (∀ n, 0 ≤ w n) ∧
        Tendsto Z l (𝓝 z) ∧
        (∀ b : ℕ → ℕ, Tendsto b atTop atTop →
          Tendsto (Z ∘ b) atTop (𝓝 z) → Tendsto (Y ∘ b) atTop (𝓝 Q)) ∧
        w =O[l] u ∧ (fun n => Z (n+1) - Z n) =O[l] w ∧
        ∃ c > (0 : ℝ), ∃ b ≥ (0 : ℝ), Drift l x w (fun n => u n ^ k) f c b) :
    Tendsto Y atTop (𝓝 Q) := by
  obtain ⟨U,a,L,D,δ,ha,hL,hD,hδ,hδ',hz,hg⟩ := potential_of_analytic h hf
  obtain ⟨k,hk,ε,hε,hε',hsum,he⟩ := allowance hu ht hs hδ
  obtain ⟨Z,z,w,x,hw,hread,hident,hupper,hjump,c,hc,b,hb,hd⟩ := hchart k hk
  have hd' := h.regular.hasStrictFDerivAt h.flat one_ne_zero
  obtain ⟨d,hd₀,A,hA,he'⟩ := gain_of_potential hd' ha hL hD hδ hz hg hc hb
  obtain ⟨H,c',C,hc',hC,hstep⟩ := exists_control
    (U := U ∘ x) hd₀ hA hδ hδ' hw hε hε'
  refine exit (H := H) (fun n => (hu n).le) ht hw hε hc' hC hδ hsum hstart hread hident hupper hjump ?_
  filter_upwards [he' hd,he.filter_mono inf_le_left] with n hn hεn
  apply hstep
  unfold Gain
  rw [hεn]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Convergence
end
