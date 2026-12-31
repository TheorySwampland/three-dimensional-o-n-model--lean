module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Center

/-! Read all powers of the period, including the inverse unit of the inner template, from the one analytic scale gauge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print


open Finset MvPowerSeries Filter
open Network.Flow (Wide)
open Network.Flow.Mark (Trace centerWeight)
open Network.Flow.Slot (Gauge factor dimension)
open Letter.Period.Separated (residue)
open scoped Classical Topology

variable {ι J : Type} [Fintype ι] [CommRing J] [Algebra ℝ J]
    (t : Trace ι J) {g : (ι → ℝ) → ℝ}

theorem take_power (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    t.take (fun z => g z ^ n) = t.take g ^ n := by
  induction n with
  | zero => simp only [pow_zero,t.fixed,map_one]
  | succ n ih =>
    simp only [pow_succ]
    rw [t.mul (f := fun z => g z ^ n) (hg.pow n) hg,ih]

theorem take_inv (hg : AnalyticAt ℝ g 0) (h₀ : g 0 ≠ 0) :
    t.take (fun z => (g z)⁻¹) * t.take g = 1 := by
  rw [← t.mul (f := fun z => (g z)⁻¹) (hg.inv h₀) hg]
  refine (t.congr (g := fun _ => 1) ?_).trans ((t.fixed _).trans (map_one _))
  filter_upwards [hg.continuousAt.eventually (eventually_ne_nhds h₀)] with z hz using inv_mul_cancel₀ hz

def scale (g : (ι → ℝ) → ℝ) (a : ℝ) := t.take fun z => a^g z

theorem scale_character (hg : AnalyticAt ℝ g 0) : Character (scale t g) := by
  have ha (x : ℝ) (hx : 0 < x) : AnalyticAt ℝ (fun z => x^g z) 0 := by
    simp only [Real.rpow_def_of_pos hx]
    have hc : AnalyticAt ℝ (fun _ : ι → ℝ => Real.log x) 0 := analyticAt_const
    exact (hc.mul hg).rexp'
  refine ⟨?_,fun x hx y hy => ?_⟩
  · simp only [scale,Real.one_rpow,t.fixed,map_one]
  simp only [scale,Real.mul_rpow hx.le hy.le]
  exact t.mul (ha x hx) (ha y hy)

variable {κ : Type} {F : Network.Flow.Frame κ} {η : Wide} {o : F.Tables} {Δ : ℝ}
    {x : (ι → ℝ) → Network.Table.Map F.Tone}

theorem scale_ratio (hs : Gauge o η Δ) (hx : AnalyticAt ℝ x 0)
    (hx₀ : x 0 = F.slice o η.width) :
    scale t (dimension o η ∘ x) F.ratio.val = t.take (factor o η ∘ x) := by
  apply t.congr
  have ht : Tendsto x (𝓝 0) (𝓝 (F.slice o η.width)) := hx₀ ▸ hx.continuousAt.tendsto
  exact ht.eventually hs.power

variable [DecidableEq ι] {D : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {χ : ℝ → Letter.Period.Separated.Quotient D M}
    (hz : ∀ i, constantCoeff (D i) = 0)

local notation "τ" => Trace.jet D M

theorem center_unit (hs : Gauge o η Δ) (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (hm : ∃ m : ℤ, F.ends.unit.val = F.period^m)
    (hc : Character χ) (hr : residue hz (χ F.period) = F.period^Δ)
    (hf : (τ).take (factor o η ∘ x) = χ F.ratio.val) :
    (τ).take (centerWeight o η x) = χ F.ends.unit.val⁻¹ := by
  obtain ⟨m,hm⟩ := hm
  have hg := hs.dimension_analytic.comp_of_eq hx hx₀
  have h₀ : residue hz (scale τ (dimension o η ∘ x) F.period) = residue hz (χ F.period) := by
    rw [hr,scale]
    change residue hz (Germ.sample D M _) = _
    rw [Germ.sample_zero _ _ hz,Function.comp_apply,hx₀,hs.height]
  have he := character_lattice hz (scale_character τ hg) hc F.period_pos h₀
    F.long_pos ((scale_ratio τ hs hx hx₀).trans hf) (-m)
  rw [zpow_neg,← hm] at he
  simp only [scale,Function.comp_apply,Real.inv_rpow F.ends.unit.property.le] at he
  change (τ).take (fun z => F.ends.unit.val ^ (-dimension o η (x z))) = _
  simp only [Real.rpow_neg F.ends.unit.property.le]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print
end
