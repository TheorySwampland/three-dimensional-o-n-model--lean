module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Laplacian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Lattice
import UniqueCFT.Analysis.HarmonicProfile

/-! The lower pairing bound removes the pole when the moving point
approaches its chosen partner. The two remaining partners stay a
positive distance away. The bounded harmonic deficit therefore
vanishes by the maximum principle on the punctured domain. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb

open Critical Critical.Interaction Filter QFTInfra.Foundation UniqueCFT
open scoped Topology ContDiff

variable {K : Kernel 2} {A : ℝ} {x : Config 2 4}

private theorem regular_loss (hc : Chart K) (hn : Newton K A)
    (ha : FirstZero.Ball.Analytic K) (hx : Function.Injective x) :
    let U := fun q => loss K ![q,x 1,x 2,x 3]
    ContDiffAt ℝ 2 U (x 0) ∧ laplacian3 U (x 0) = 0 := by
  let W (i j k : Fin 4) (u : Point 2) := pair K (x j) (x k) * (A / radius (u - x i))
  have h₁ := hx.ne (show (0:Fin 4) ≠ 1 by decide)
  have h₂ := hx.ne (show (0:Fin 4) ≠ 2 by decide)
  have h₃ := hx.ne (show (0:Fin 4) ≠ 3 by decide)
  have he : (fun u => loss K ![u,x 1,x 2,x 3]) =ᶠ[𝓝 (x 0)]
      (fun u => W 1 2 3 u + W 2 1 3 u + W 3 1 2 u - four K ![u,x 1,x 2,x 3]) := by
    filter_upwards [continuousAt_id.eventually_ne h₁, continuousAt_id.eventually_ne h₂,
      continuousAt_id.eventually_ne h₃] with u hu hv hw
    change pair K u (x 1) * pair K (x 2) (x 3) + pair K u (x 2) * pair K (x 1) (x 3) +
      pair K u (x 3) * pair K (x 1) (x 2) - _ = _
    rw [hn u _ hu,hn u _ hv,hn u _ hw]
    simp only [W,mul_comm (pair K _ _)]
  have hW (i j k : Fin 4) (hi : x 0 ≠ x i) :
      ContDiffAt ℝ 2 (W i j k) (x 0) ∧ laplacian3 (W i j k) (x 0) = 0 := by
    have ht := (contDiffAt_newton A hi).of_le (show 2 ≤ (∞ : WithTop ℕ∞) by simp)
    refine ⟨contDiffAt_const.mul ht,?_⟩
    unfold W
    erw [laplacian3_const_mul _ ht,laplacian3_newton A hi,mul_zero]
  obtain ⟨hd,hl⟩ := hW 1 2 3 h₁
  obtain ⟨hd',hl'⟩ := hW 2 1 3 h₂
  obtain ⟨hd'',hl''⟩ := hW 3 1 2 h₃
  have hf : AnalyticAt ℝ (four K) x := ha 4 _ x hx
  have ht : ContDiffAt ℝ 2 (fun u => four K ![u,x 1,x 2,x 3]) (x 0) :=
    (analyticAt_insert_first hf).contDiffAt
  refine ⟨(((hd.add hd').add hd'').sub ht).congr_of_eventuallyEq he,?_⟩
  rw [laplacian3_congr he,laplacian3_sub ((hd.add hd').add hd'') ht,
    laplacian3_add (hd.add hd') hd'',laplacian3_add hd hd',hl,hl',hl'',
    harmonic_four hc hn ha hx]
  norm_num

private theorem triple_injective (hx : Function.Injective x) {q : Point 2}
    (hq : ∀ i : Fin 3, q ≠ ![x 1,x 2,x 3] i) :
    Function.Injective ![q,x 1,x 2,x 3] := by
  have h₁ : q ≠ x 1 := hq 0
  have h₂ : q ≠ x 2 := hq 1
  have h₃ : q ≠ x 3 := hq 2
  have ha := hx.ne (show (1:Fin 4) ≠ 2 by decide)
  have hb := hx.ne (show (1:Fin 4) ≠ 3 by decide)
  have hc := hx.ne (show (2:Fin 4) ≠ 3 by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem profile {m a b c d u v w A B C : ℝ} (h : Bounds m a b c)
    (hd : 0 < d) (ha : d ≤ u → a ≤ A / d)
    (hb : d ≤ v → b ≤ B / d) (hc : d ≤ w → c ≤ C / d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h₁ : 2*d ≤ u + v) (h₂ : 2*d ≤ u + w) (h₃ : 2*d ≤ v + w) :
    a + b + c - m ≤ (A + B + C) / d := by
  rw [add_div,add_div]
  by_cases hu : d ≤ u
  · by_cases hv : d ≤ v
    · linarith only [h.third,ha hu,hb hv,div_nonneg hC hd.le]
    linarith only [h.second,ha hu,hc (by linarith only [hv,h₃]),div_nonneg hB hd.le]
  linarith only [h.first,hb (by linarith only [hu,h₁]),hc (by linarith only [hu,h₂]),
    div_nonneg hA hd.le]

private theorem majorant (h : Readings K) (hn : Newton K A) (hx : Function.Injective x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : Point 2, (∀ i : Fin 3, q ≠ ![x 1,x 2,x 3] i) →
      ∀ d > (0:ℝ), 2*d ≤ radius (q - x 1) + radius (q - x 2) →
        2*d ≤ radius (q - x 1) + radius (q - x 3) →
        2*d ≤ radius (q - x 2) + radius (q - x 3) →
        loss K ![q,x 1,x 2,x 3] ≤ B/d := by
  let b (j k : Fin 4) := |A * pair K (x j) (x k)|
  refine ⟨b 2 3 + b 1 3 + b 1 2,by unfold b; positivity,fun q hq d hd h₁ h₂ h₃ => ?_⟩
  have hu (i j k : Fin 4) (hi : q ≠ x i) (hr : d ≤ radius (q - x i)) :
      pair K q (x i) * pair K (x j) (x k) ≤ b j k / d := by
    rw [hn q _ hi,div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (le_abs_self _) (hd.le.trans hr)).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hd hr)
  exact profile (h.bounds (triple_injective hx hq)) hd (hu 1 2 3 (hq 0))
    (hu 2 1 3 (hq 1)) (hu 3 1 2 (hq 2))
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) h₁ h₂ h₃

theorem loss_zero (h : Readings K) (hc : Chart K) (hn : Newton K A)
    (ha : FirstZero.Ball.Analytic K) (hx : Function.Injective x) : loss K x = 0 := by
  let V : Fin 3 → Point 2 := ![x 1,x 2,x 3]
  let U := fun q => loss K ![q,x 1,x 2,x 3]
  have hx₀ : ∀ i, x 0 ≠ V i := by
    intro i
    fin_cases i <;> apply hx.ne <;> decide
  have he : U (x 0) = loss K x := by
    apply congrArg (loss K)
    funext i
    fin_cases i <;> rfl
  apply le_antisymm _ (sub_nonneg.mpr (h.bounds hx).upper)
  change loss K x ≤ 0
  rw [← he]
  obtain ⟨B,hB,hb⟩ := majorant h hn hx
  let d := min ‖x 1 - x 2‖ (min ‖x 1 - x 3‖ ‖x 2 - x 3‖) / 2
  have hd : 0 < d := half_pos (lt_min
    (norm_sub_pos_iff.mpr (hx.ne (by decide))) (lt_min
      (norm_sub_pos_iff.mpr (hx.ne (by decide))) (norm_sub_pos_iff.mpr (hx.ne (by decide)))))
  have h₂ : 2*d = min ‖x 1 - x 2‖ (min ‖x 1 - x 3‖ ‖x 2 - x 3‖) := by
    unfold d
    ring
  refine harmonic_le_zero_of_finite_punctures (u := U) V ?_
    (div_nonneg hB hd.le) ?_ ?_ hx₀
  · intro q hq
    obtain ⟨hr,hl⟩ := regular_loss hc hn ha (triple_injective hx hq)
    exact ⟨hr,hl.ge⟩
  · intro q hq
    refine hb q hq d hd ?_ ?_ ?_
    · exact h₂.le.trans ((min_le_left ..).trans (pair_radius_lower _ _ _))
    · exact h₂.le.trans (((min_le_right ..).trans (min_le_left ..)).trans (pair_radius_lower _ _ _))
    exact h₂.le.trans (((min_le_right ..).trans (min_le_right ..)).trans (pair_radius_lower _ _ _))
  intro ε hε
  let r := B/ε + 1
  have hr : 0 < r := by unfold r; positivity
  let m := max ‖x 1‖ (max ‖x 2‖ ‖x 3‖)
  refine ⟨r+m,fun q hq hR => ?_⟩
  have hdist (i : Fin 4) (hi : ‖x i‖ ≤ m) : r ≤ radius (q - x i) :=
    (by linarith only [hi,hR] : r ≤ ‖q‖ - ‖x i‖).trans
      ((norm_sub_norm_le q (x i)).trans (norm_le_euclidean_radius _))
  have h₁ := hdist 1 (le_max_left ..)
  have h₂ := hdist 2 ((le_max_left ..).trans (le_max_right ..))
  have h₃ := hdist 3 ((le_max_right ..).trans (le_max_right ..))
  refine (hb q hq r hr (by linarith only [h₁,h₂]) (by linarith only [h₁,h₃])
    (by linarith only [h₂,h₃])).trans ((div_le_iff₀ hr).mpr ?_)
  unfold r
  rw [mul_add,mul_div_cancel₀ _ hε.ne']
  linarith only [hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb
