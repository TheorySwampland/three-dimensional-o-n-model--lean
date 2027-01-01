module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Analytic

/-! Keep the original letter coefficients when the physical input
moves. Only the two colour vectors supplied to the finite word product
move before the final normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local

open Filter Critical Network Network.Flow Finset
open Network.Flow.Slot (Mass scale)
open Network.Eliminate (low)
open Letter.Period.Magnetic.Report
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration Acceleration.Menu
open scoped Topology Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {Δ p d u σ : ℝ} {m : ℕ}

local notation "E" => Mass F u
local notation "Z" => Table.Map F.Tone × (A → E)

section
variable (s : Signal A F u Δ σ) (j n k : ℕ)

def vector (z : Z) (c : Fin 2) :=
  Signal.units F j n Δ • s.factor 0 k •
    (s.R.main k c z.1 (s.R.scalar s.mark z.1 z.2) + s.R.rest s.mark k c z.1 z.2)

theorem stable : Tendsto (vector s j n k) (𝓝 (s.R.base,s.input 0)) (𝓝 (s.vector j n 0 k)) := by
  refine tendsto_pi_nhds.mpr fun c => ?_
  let z := (s.R.base,s.input 0)
  have hx := (ContinuousLinearMap.fst ℝ (Table.Map F.Tone) (A → E)).analyticAt z
  have hy := (ContinuousLinearMap.snd ℝ (Table.Map F.Tone) (A → E)).analyticAt z
  have ha := analytic_apply ((s.R.analytic_scalar s.mark).comp_of_eq hx rfl) hy
  have hm := analytic_apply ((s.R.analytic_main k c).comp_of_eq hx rfl) ha
  have hr := analytic_apply ((s.R.analytic_rest s.mark k c).comp_of_eq hx rfl) hy
  exact (((hm.add hr).continuousAt.tendsto.const_smul (s.factor 0 k)).const_smul
    (Signal.units F j n Δ))

theorem combined (S : Step F u Δ σ m A Θ) (hop : S.op = s.R) (hm : S.mark = s.mark)
    (z : Z) (c : Fin 2) :
    vector s j n k z c = Signal.units F j n Δ • s.factor 0 k • S.combined z.1 z.2 k (.inl c) := by
  rw [Step.combined,Fintype.sum_bool,Step.scalar,hop,hm]
  rfl

end

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {Q : FieldLaw 2}
    [FiniteDimensional ℝ (low Q Δ p)] {η : Wide} (X : High.Supply κ Q Δ p d u η)
    {R : Replacement X.F u Δ σ} {β w j n : ℕ}

theorem physical (hβ : X.F.period = width β) (hs : Size X.F (scale X.F w).val j n)
    (hl : ∀ c, R.leg c R.base = X.F.ends.unit.val^(-Δ) • Slot.point η (X.h.centerLeg X.c c))
    (mark : Fin 2 → A → ℝ) (ε H : ℝ) :
    ∃ C ≥ (1:ℝ), ∃ D : ℕ → ℝ, ∃ l : ℕ, 0 < l ∧
      ∀ a ≥ l, w < a ∧ n < a ∧
      (∀ i, Fits X.F u (scale X.F w).val (level X β (a-w)) j n (X.F.ends.inner i)) ∧
      ∀ (Y : A → Mass X.F u) (hY : Bounded R mark ε H Y),
      ∀ᶠ z in 𝓝 (R.base,Y),
        Responds X (constant X hY) (scale X.F w).val (level X β (a-w)) j n 0
          (a-n) (vector (constant X hY) j n (a-n) z) C (D a) := by
  obtain ⟨C,hC,D,h⟩ := local_box X hβ hs hl mark ε H
  have hf := eventually_all.mpr fun i => hs.fits X.h.lower X.h.upper
    (M := fun a => level X β (a-w)) ((level_limit X hβ).comp (tendsto_sub_atTop_nat w))
    (X.h.fit.inner i) (X.h.fit.low i)
  obtain ⟨l,hl⟩ := eventually_atTop.1 (h.and hf)
  refine ⟨C,hC,D,l+1,Nat.succ_pos _,fun a ha => ?_⟩
  obtain ⟨⟨hw,hn,hh⟩,hi⟩ := hl a (by omega)
  exact ⟨hw,hn,hi,fun Y hY => (stable (constant X hY) j n (a-n)).eventually (hh Y hY)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local
end
