module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.External
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Power

/-! The two outer probes identify the leading scalar from the degree-zero coefficients of the observed loops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ Filter
open scoped Topology

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] {F : Frame κ} {u γ Δ : ℝ} {η : Wide} {o : F.Tables}
local notation "Z" => (ι → ℝ)
local notation "W" => Mass F u
local notation "X" => Table.Map F.Tone

structure SpectralWindow (o : F.Tables) (η : Wide) (Δ γ : ℝ) : Prop where
  gauge : Gauge o η Δ
  gap : F.ratio.val^Δ < γ
  unit : IsUnit (denominator F γ (ladders o η (F.slice o η.width)))

def frequency (o : F.Tables) (η : Wide) (γ : ℝ) (x : Z → X) (z : Z) : ℝ :=
  γ * (factor o η (x z))⁻¹

variable (s : SpectralWindow o η Δ γ) {x : (ι → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)

omit [Fintype ι] in
include s hx₀ in
theorem SpectralWindow.expanding : 1 < frequency o η γ x 0 := by
  rw [frequency,hx₀,s.gauge.initial,← div_eq_mul_inv]
  exact (one_lt_div (Real.rpow_pos_of_pos F.ratio.property _)).mpr s.gap

include s hx hx₀ in
theorem SpectralWindow.decay : AnalyticAt ℝ (fun z => (factor o η (x z))⁻¹) 0 :=
  (s.gauge.analytic.comp_of_eq hx hx₀).inv (show factor o η (x 0) ≠ 0 by
    rw [hx₀]; exact s.gauge.positive.ne')

namespace Room

variable [DecidableEq ι] (h : Room F u η γ) (p : Placement F u)
    {D : ι → MvPowerSeries ι ℝ} {M : ℕ} {k : ℕ} {I : (ι → ℝ) → Fin 2 → Mass F u}
    (hi : AnalyticAt ℝ I 0)
local notation "J" => Separated.Quotient D M

/-- Each probe has the same leading term after restoring the distance
factor in the two-point function. -/
def Probes (o : F.Tables) (k : ℕ) (x : Z → X) (I : Z → Fin 2 → W)
    (D : ι → MvPowerSeries ι ℝ) (M : ℕ) (a : Separated.Quotient D M) : Prop :=
  ∀ c, ∃ w b v q,
    (h.display p o x (fun z => I z c) (h.probe o k c ∘ x)).Forward D M
      (frequency o η γ x) w b v q ∧
    sample D M (fun z => (factor o η (x z))^(2*k)) * q = a

include s hx hx₀ hi

theorem normalize {a : J} (he : h.Probes p o k x I D M a) :
    sample D M (fun z => h.first p o k (x z) (I z)) = a := by
  let f (c : Fin 2) := fun z => h.probe o k c (x z) (I z c - h.residual p o 0 (x z) (I z c))
  have hc (c : Fin 2) : AnalyticAt ℝ (fun z => I z c) 0 :=
    ((ContinuousLinearMap.proj c : (Fin 2 → W) →L[ℝ] W).analyticAt _).comp hi
  have hp (c) := (h.probe_analytic o k c (x 0)).comp hx
  have hr := (h.residual_analytic p o s.unit 0).comp_of_eq hx hx₀
  have hf (c) : AnalyticAt ℝ (f c) 0 :=
    analytic_apply (hp c) ((hc c).sub (analytic_apply hr (hc c)))
  simp only [first_apply]
  have hw : AnalyticAt ℝ (fun z => (factor o η (x z))^(2*k)) 0 :=
    (s.gauge.analytic.comp_of_eq hx hx₀).pow (2*k)
  refine Grid.average D M hw hf ?_
  intro c
  obtain ⟨w,b,v,q,hv,hq⟩ := he c
  have hn : AnalyticAt ℝ (frequency o η γ x) 0 :=
    (show AnalyticAt ℝ (fun _ : Z => γ) 0 from analyticAt_const).mul (s.decay hx hx₀)
  have hl := h.pairing_split s.unit hx hx₀ (hc c) (hp c) hn (s.expanding hx₀) hv 0
  rw [hv.base,Grid.scalar] at hl
  simp only [display_zero,pow_zero,one_mul,Function.comp_apply] at hl
  have hq' : sample D M (f c) = q := by
    simp only [f,map_sub]
    refine (Grid.sub D M (analytic_apply (hp c) (hc c))
      (analytic_apply (hp c) (analytic_apply hr (hc c)))).trans ?_
    simp only [Function.comp_apply]
    rw [hl,add_sub_cancel_right]
  rw [hq',hq]

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
