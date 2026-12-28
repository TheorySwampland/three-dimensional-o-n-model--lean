module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Dipole

/-! The exterior bound and one saturated mixed pairing force
strong convergence of the true continuum exterior projections.
The norm of the unprojected dipoles is unrestricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {r B : ℝ} {v w : Magnetic Q} {F : Test}

theorem tested (ht : Tested v r B) (hB : 0 ≤ B) : ‖predict r v‖ ≤ B := by
  rcases (norm_nonneg (predict r v)).eq_or_lt with hz|hp
  · exact hz.ge.trans hB
  apply le_of_mul_le_mul_right _ hp
  rw [← sq,← real_inner_self_eq_norm_sq,inner (predict_mem r v)]
  exact test ht (predict_mem r v)

theorem outside {s : ℝ} (hrs : r ≤ s) (hF : Outside s F) : Outside r F := by
  intro ω η he
  exact hF ω η fun g hg => he _ fun x hx => hg x (hx.trans hrs)

theorem annular (hr : r ≤ a/4) (hF : Annular a F) : Outside r F := by
  intro ω η he
  exact hF ω η fun g hg => he _ fun x hx => hg _ fun hs => hs.1.not_ge (hx.trans hr)

theorem germ (hv : Germ a v) (hr : r ≤ a/4) : v ∈ space Q r := by
  suffices v ∈ closure (space Q r : Set (Magnetic Q)) by rwa [(closed Q r).closure_eq] at this
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨F,hF,hh⟩ := hv.approx hδ
  exact ⟨_,mem (annular hr hF),by rwa [dist_eq_norm]⟩

variable {X : ℕ → Pulse} {hQ : HasProducts Q}

theorem upper (h : Estimate X hQ) (he : 0 < ε) :
    ∀ᶠ m in atTop, ‖predict (1/4) ((X m).value hQ)‖ ≤ 1+ε := by
  filter_upwards [h _ he] with m hm
  obtain ⟨s,_,hs,ht⟩ := hm
  exact tested (fun F hF => ht F (outside hs.le hF)) (by positivity)

theorem limit (he : Estimate X hQ) (hv : Germ 1 v) (hn : ‖v‖ = 1)
    (hm : Tendsto (fun m => ⟪(X m).value hQ,v⟫_ℝ) atTop (𝓝 1)) :
    Tendsto (fun m => predict (1/4) ((X m).value hQ)) atTop (𝓝 v) := by
  let V := fun m => predict (1/4) ((X m).value hQ)
  have hy : Tendsto (fun m => ⟪V m,v⟫_ℝ) atTop (𝓝 1) :=
    hm.congr fun _ => (inner (germ hv le_rfl)).symm
  have hx : Tendsto (fun m => ‖V m‖) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [upper he (half_pos hδ),
      hy.eventually_const_lt (sub_lt_self 1 hδ)] with m hu hl
    have hle := real_inner_le_norm (V m) v
    rw [hn,mul_one] at hle
    change ‖V m‖ ≤ 1+δ/2 at hu
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hl,hle],by linarith only [hu,hδ]⟩
  have hz := (((hx.pow 2).sub (hy.const_mul 2)).add_const (‖v‖^2)).sqrt
  rw [show (1:ℝ)^2 - 2*1 + ‖v‖^2 = 0 by rw [hn]; norm_num,Real.sqrt_zero] at hz
  refine tendsto_iff_dist_tendsto_zero.mpr (hz.congr fun m => ?_)
  change Real.sqrt (‖V m‖^2 - 2 * ⟪V m,v⟫_ℝ + ‖v‖^2) = dist (V m) v
  rw [← norm_sub_sq_real,Real.sqrt_sq (norm_nonneg _),dist_eq_norm]

theorem pair (he : Estimate X hQ) (hv : Germ 1 v) (hn : ‖v‖ = 1)
    (hm : Tendsto (fun m => ⟪(X m).value hQ,v⟫_ℝ) atTop (𝓝 1)) (hw : w ∈ space Q (1/4)) :
    Tendsto (fun m => ⟪(X m).value hQ,w⟫_ℝ) atTop (𝓝 ⟪v,w⟫_ℝ) :=
  ((limit he hv hn hm).inner (𝕜 := ℝ) (tendsto_const_nhds (x := w))).congr
    fun _ => inner hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
