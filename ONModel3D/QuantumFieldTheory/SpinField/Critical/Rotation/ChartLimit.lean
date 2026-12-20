module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Mollifier

/-! A Lipschitz bound local to a single ordering gives a continuous
representative for all words at once. The same probes make every
simultaneous permutation exact before the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Metric Set
open scoped Topology NNReal Classical

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {μ : FieldLaw N} {n : ℕ}

def LocalMollifier (M : MomentFamily N) : Prop :=
  ∀ (n : ℕ) (a : Fin n → Fin N) (x : Config 2 n), x ∈ chart n →
    ∃ R > (0:ℝ), ∃ C : ℝ≥0, ∀ᶠ m in atTop, LipschitzOnWith C (mollify M a m) (ball x R)

private def chartLimit (M : MomentFamily N) : Kernel N :=
  fun n a => (chart n).piecewise (fun x => |limUnder atTop (fun m => mollify M a m x)|) 0

private theorem Represents.chartLimit_ae (hd : Represents M K) (a : Fin n → Fin N) :
    chartLimit M n a =ᵐ[volume] K n a := by
  have hn := (hd (throughWord a) n).2.1
  simp only [throughWord_self] at hn
  filter_upwards [hd.ae_mollify a,chart_ae n] with x hx h
  simp only [chartLimit,Set.piecewise,h,ite_true,hx.limUnder_eq,abs_of_nonneg (hn x)]

private theorem Represents.chartLimit_continuous (hd : Represents M K) (hl : LocalMollifier M)
    (a : Fin n → Fin N) :
    ContinuousOn (fun x => |limUnder atTop (fun m => mollify M a m x)|) (chart n) := by
  intro x hx
  obtain ⟨R,hR,C,hC⟩ := hl n a x hx
  have h := (NonzeroQFT.lipschitzOnWith_limUnder_of_ae_tendsto
    (hd.ae_mollify a) isOpen_ball hC).1
  exact (h.continuousOn.continuousAt (ball_mem_nhds x hR)).abs.continuousWithinAt

private theorem Represents.chartLimit_represents (hd : Represents M K) (hl : LocalMollifier M) :
    Represents M (chartLimit M) := by
  intro l n
  have H := hd l n
  have he := hd.chartLimit_ae (l n)
  refine ⟨(hd.chartLimit_continuous hl (l n)).measurable_piecewise
    continuousOn_const (chart_open n).measurableSet,?_,?_,?_⟩
  · intro x
    simp only [chartLimit,Set.piecewise,Pi.zero_apply]
    split <;> simp
  · intro R δ hδ
    obtain ⟨C,hC⟩ := H.2.2.1 R δ hδ
    exact ⟨C,(hC.and (ae_restrict_of_ae he)).mono fun x h => h.2.trans_le h.1⟩
  · intro f hf hs
    obtain ⟨hi,hf'⟩ := H.2.2.2 f hf hs
    have hmul : (fun x => (K n (l n) x : ℂ) * f x) =ᵐ[volume]
        (fun x => (chartLimit M n (l n) x : ℂ) * f x) := by
      filter_upwards [he] with x hx
      rw [hx]
    exact ⟨hi.congr hmul,hf'.trans (integral_congr_ae hmul)⟩

theorem Represents.chart_of_local (hd : Represents M K) (hm : RepresentsMoments μ M)
    (hl : LocalMollifier M) : ∃ H, ChartDensity M H := by
  refine ⟨chartLimit M,hd.chartLimit_represents hl,fun n a => ?_,fun n a π x hx => ?_⟩
  · apply (hd.chartLimit_continuous hl a).congr
    intro x hx
    simp [chartLimit,hx]
  · simp only [chartLimit,Set.piecewise,hx,chart_permute hx π,ite_true,mollify_permute hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
