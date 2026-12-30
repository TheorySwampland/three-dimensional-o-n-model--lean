module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Normalize

/-! The normalized local replacement is an analytic operator. It has the prescribed external readings in the stationary quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ Filter
open scoped Topology

namespace Room

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] {F : Frame κ} {u γ : ℝ} {η : Wide}
    (h : Room F u η γ) (p : Placement F u) (o : F.Tables)
local notation "Z" => (ι → ℝ)
local notation "V" => (κ → ℝ)
local notation "W" => Mass F u
local notation "X" => Table.Map F.Tone

variable {Δ : ℝ}

/-- The replacement of a local color component after `n` radial steps. -/
def replacement (k n : ℕ) (c : Fin 2) (x : X) : (Fin 2 → W) →L[ℝ] W :=
  ((factor o η x)⁻¹)^n • (h.first p o k x).smulRight (h.phi p o c x) +
    (h.residual p o n x).comp (ContinuousLinearMap.proj c)

theorem replacement_apply (k n : ℕ) (c : Fin 2) (x : X) (I : Fin 2 → W) :
    h.replacement p o k n c x I = ((factor o η x)⁻¹)^n •
      (h.first p o k x I • h.phi p o c x) + h.residual p o n x (I c) := rfl

theorem replacement_formula (hg : Gauge o η Δ) (k n : ℕ) (c : Fin 2) :
    ∀ᶠ x in 𝓝 (F.slice o η.width), ∀ I : Fin 2 → W,
      h.replacement p o k n c x I = F.ratio.val^(-(dimension o η x * n)) •
        (h.first p o k x I • h.phi p o c x) + h.residual p o n x (I c) := by
  filter_upwards [hg.power] with x hx I
  rw [replacement_apply,Real.rpow_neg F.ratio.property.le,Real.rpow_mul F.ratio.property.le,
    Real.rpow_natCast,hx,inv_pow]

theorem replacement_analytic (s : SpectralWindow o η Δ γ) (k n : ℕ) (c : Fin 2) :
    AnalyticAt ℝ (h.replacement p o k n c) (F.slice o η.width) := by
  have ht := ((StrongDual.smulRightL ℝ (Fin 2 → W) W).analyticAt_bilinear _).comp
    ((h.first_analytic p o s.gauge s.unit k).prod (h.phi_analytic p o s.gauge c))
  exact (((s.gauge.analytic.inv s.gauge.positive.ne').pow n).smul ht).add
    (analytic_comp (h.residual_analytic p o s.unit n) analyticAt_const)

variable [DecidableEq ι] {D : ι → MvPowerSeries ι ℝ} {M : ℕ} {x : (ι → ℝ) → Table.Map F.Tone}
    {I : (ι → ℝ) → Fin 2 → Mass F u} {O : (ι → ℝ) → Mass F u →L[ℝ] ℝ} {k : ℕ}
local notation "J" => Separated.Quotient D M

/-- One scalar reading at each scale, with its leading term constrained
by two probes. All sequences on the left include the radius weight. -/
def Reads (p : Placement F u) (o : F.Tables) (k : ℕ) (D : ι → MvPowerSeries ι ℝ)
    (M : ℕ) (x : Z → X) (I : Z → Fin 2 → W) (O : Z → W →L[ℝ] ℝ)
    (c : Fin 2) (v : ℕ → Separated.Quotient D M) : Prop :=
  ∃ a w b, h.Probes p o k x I D M a ∧
    (h.display p o x (fun z => I z c) O).Forward D M (frequency o η γ x) w b v
      (a * sample D M (fun z => O z (h.phi p o c (x z))))

variable {p o}

theorem replace_reading (s : SpectralWindow o η Δ γ)
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (hi : AnalyticAt ℝ I 0) (ho : AnalyticAt ℝ O 0) {c : Fin 2} {v : ℕ → J}
    (he : h.Reads p o k D M x I O c v) (n : ℕ) :
    (γ⁻¹)^n • v n = sample D M (fun z => O z (h.replacement p o k n c (x z) (I z))) := by
  obtain ⟨a,w,b,hp,hv⟩ := he
  have hn : AnalyticAt ℝ (frequency o η γ x) 0 :=
    (show AnalyticAt ℝ (fun _ : Z => γ) 0 from analyticAt_const).mul (s.decay hx hx₀)
  have hc : AnalyticAt ℝ (fun z => I z c) 0 :=
    ((ContinuousLinearMap.proj c : (Fin 2 → W) →L[ℝ] W).analyticAt _).comp hi
  have hf := analytic_apply ((h.first_analytic p o s.gauge s.unit k).comp_of_eq hx hx₀) hi
  have hg := analytic_apply ho ((h.phi_analytic p o s.gauge c).comp_of_eq hx hx₀)
  have hr := analytic_apply ho (analytic_apply ((h.residual_analytic p o s.unit n).comp_of_eq hx hx₀) hc)
  simp only [Function.comp_apply] at hf hg hr
  have ha : sample D M (fun z => h.first p o k (x z) (I z)) = a :=
    h.normalize (s := s) (hx := hx) (hx₀ := hx₀) (p := p) (hi := hi) hp
  rw [h.pairing_split s.unit hx hx₀ hc ho hn (s.expanding hx₀) hv n,← ha,← sample_mul D M hf hg]
  simp only [replacement_apply,map_add,map_smul,smul_eq_mul]
  exact Grid.unweight D M h.radius (s.decay hx hx₀) (hf.mul hg) hr n

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
