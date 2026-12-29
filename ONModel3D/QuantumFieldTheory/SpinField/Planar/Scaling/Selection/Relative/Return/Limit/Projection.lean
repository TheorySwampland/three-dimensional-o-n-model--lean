module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Projection.Operator
public import Mathlib.MeasureTheory.Function.L2Space
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Weak

/-! Test a bounded weak limit by strongly converging observations.
In particular, an identity with a projected observation survives
when both the observation and its projection have strong limits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter MeasureTheory
open Recovery.Separation.Transfer (Square)
open scoped InnerProductSpace Topology ENNReal

theorem square_tendsto {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {f : ℕ → Ξ → ℝ} {g : Ξ → ℝ} (h : Square ρ f g)
    {x : ℕ → Lp ℝ 2 ρ} {y : Lp ℝ 2 ρ}
    (hx : ∀ n, ⇑(x n) =ᵐ[ρ] f n) (hy : ⇑y =ᵐ[ρ] g) :
    Tendsto x atTop (𝓝 y) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hl := h.limit.sqrt
  rw [Real.sqrt_zero] at hl
  refine hl.congr fun n => ?_
  have hdiff := (Lp.coeFn_sub (x n) y).trans ((hx n).sub hy)
  have hn : (∫ ξ, (f n ξ - g ξ)^2 ∂ρ) = ‖x n-y‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hdiff] with ξ hξ
    rw [Real.inner_apply,hξ,Pi.sub_apply,pow_two]
  rw [hn,Real.sqrt_sq (norm_nonneg _)]

variable {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l : Filter α} {x z z' : α → H} {y v v' : H} {B : ℝ}

theorem WeakLimit.inner_tendsto (hx : WeakLimit l x y) (hB : ∀ᶠ i in l, ‖x i‖ ≤ B)
    (hz : Tendsto z l (𝓝 v)) : Tendsto (fun i => ⟪x i,z i⟫_ℝ) l (𝓝 ⟪y,v⟫_ℝ) := by
  have hnorm := (tendsto_iff_norm_sub_tendsto_zero.mp hz).const_mul B
  rw [mul_zero] at hnorm
  have hdiff : Tendsto (fun i => ⟪x i,z i-v⟫_ℝ) l (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hnorm
    filter_upwards [hB] with i hi
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  have hfix : Tendsto (fun i => ⟪x i,v⟫_ℝ) l (𝓝 ⟪y,v⟫_ℝ) := by
    simpa only [innerSL_apply_apply,real_inner_comm v] using hx (innerSL ℝ v)
  simpa only [inner_sub_right,sub_add_cancel,zero_add] using hdiff.add hfix

theorem WeakLimit.inner_eq [l.NeBot] (hx : WeakLimit l x y) (hB : ∀ᶠ i in l, ‖x i‖ ≤ B)
    (hz : Tendsto z l (𝓝 v)) (hz' : Tendsto z' l (𝓝 v'))
    (he : ∀ᶠ i in l, ⟪x i,z i⟫_ℝ = ⟪x i,z' i⟫_ℝ) : ⟪y,v⟫_ℝ = ⟪y,v'⟫_ℝ :=
  tendsto_nhds_unique ((hx.inner_tendsto hB hz).congr' he) (hx.inner_tendsto hB hz')

section Coupling

open Selection.Letter.Packet.Field.Plane

variable {Ξ Ω Λ : Type*} {U : MeasurableSpace Ω} {D : ℕ → MeasurableSpace Λ}
    [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
    {ρ : Measure Ξ} {μ : Measure Ω} {ν : Measure Λ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {G : Ξ → Ω} {π : ℕ → Ξ → Λ}
    {u : Filter ℕ} [u.NeBot] {C : ℝ}

theorem coupled_projection (hU : U ≤ mΩ) (hD : ∀ n, D n ≤ mΛ)
    (hG : MeasurePreserving G ρ μ) (hπ : ∀ n, MeasurePreserving (π n) ρ ν)
    (hu : u ≤ atTop) (X : Lp ℝ 2 μ) (Z : ℕ → Λ → ℝ)
    (hZ : ∀ n, MemLp (Z n) 2 ν)
    (hraw : Square ρ (fun n => Z n ∘ π n) (X ∘ G))
    (hproj : Square ρ (fun n => ν[Z n | D n] ∘ π n) (μ[⇑X | U] ∘ G))
    (b : ℕ → Lp ℝ 2 ν) (g : Lp ℝ 2 ρ)
    (hb : ∀ n, AEStronglyMeasurable[D n] (b n) ν)
    (hweak : WeakLimit u (fun n => Lp.compMeasurePreservingₗᵢ ℝ (π n) (hπ n) (b n)) g)
    (hbound : ∀ᶠ n in u, ‖Lp.compMeasurePreservingₗᵢ ℝ (π n) (hπ n) (b n)‖ ≤ C) :
    ⟪g,Lp.compMeasurePreservingₗᵢ ℝ G hG X⟫_ℝ =
      ⟪g,Lp.compMeasurePreservingₗᵢ ℝ G hG (Projection.operator μ hU X)⟫_ℝ := by
  let J (n : ℕ) := Lp.compMeasurePreservingₗᵢ ℝ (π n) (hπ n) (p := 2) (E := ℝ)
  let T := Lp.compMeasurePreservingₗᵢ ℝ G hG (p := 2) (E := ℝ)
  let z (n : ℕ) := (hZ n).toLp (Z n)
  have hl : Tendsto (fun n => J n (z n)) atTop (𝓝 (T X)) :=
    square_tendsto hraw (fun n => (Lp.coeFn_compMeasurePreserving _ (hπ n)).trans
      ((hπ n).quasiMeasurePreserving.ae_eq_comp (hZ n).coeFn_toLp))
      (Lp.coeFn_compMeasurePreserving X hG)
  have ht : Tendsto (fun n => J n (Projection.operator ν (hD n) (z n))) atTop
      (𝓝 (T (Projection.operator μ hU X))) := by
    refine square_tendsto hproj (fun n => ?_) ?_
    · refine (Lp.coeFn_compMeasurePreserving _ (hπ n)).trans
        ((hπ n).quasiMeasurePreserving.ae_eq_comp ?_)
      exact (Projection.represents (hD n) (z n)).trans
        (condExp_congr_ae (m := D n) (hZ n).coeFn_toLp)
    · exact (Lp.coeFn_compMeasurePreserving _ hG).trans
        (hG.quasiMeasurePreserving.ae_eq_comp (Projection.represents hU X))
  refine hweak.inner_eq hbound (hl.mono_left hu) (ht.mono_left hu) (Eventually.of_forall fun n => ?_)
  change ⟪J n (b n),J n (z n)⟫_ℝ = ⟪J n (b n),J n (Projection.operator ν (hD n) (z n))⟫_ℝ
  rw [(J n).inner_map_map,(J n).inner_map_map,real_inner_comm (z n) (b n),
    real_inner_comm (Projection.operator ν (hD n) (z n)) (b n)]
  exact (Projection.inner (hD n) (z n) (hb n)).symm

omit [IsFiniteMeasure μ] in
theorem readable_of_projection (hU : U ≤ mΩ) (f : Lp ℝ 2 μ)
    (he : ∀ X : Lp ℝ 2 μ, ⟪f,X⟫_ℝ = ⟪f,Projection.operator μ hU X⟫_ℝ) :
    AEStronglyMeasurable[U] f μ := by
  have hf : Projection.operator μ hU f = f :=
    ext_inner_right ℝ fun X => (Projection.symmetric hU f X).trans (he X).symm
  rw [← hf]
  exact Projection.range hU f

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
