module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Total

/-! The projected action and the full private row agree modulo the kernel of every exterior observation. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Initial.Place (Invariant)
open Report (Step Active Mode)
open Placement (Layout)
open Local (letter multiply)
open Initial.Step (stage level mask)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries Filter
open scoped Classical Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Group3 Signed bits)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Letter.Packet.Field.Symmetry (Compatible)

variable {κ ι A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u v b γ Δ σ : ℝ} {n m : ℕ} {η : Wide}
    {P : Probes n F u} {Q : Probes n F v} {R : Family → Jet ℂ n}
    (S : Report.Step F u Δ σ m A Θ) (H : Report.Region S.grading u v S.r b)
local notation "E" => (A → Mass F u)


variable (ρ : Group3 →* Equiv.Perm A) (K : Reference.Channel (width m) A)
    (hk : Compatible ρ K)

def normalized (ρ : Group3 →* Equiv.Perm A) (η : Wide) (Y : E) : Prop :=
  (∑ a, Y a = Report.vacuum F u η) ∧ Initial.Orbit.project ρ Y = Y

theorem normalized_action (x : Table.Map F.Tone) (Y : E) :
    normalized ρ S.η (S.action (Initial.Orbit.project ρ) x Y) :=
  ⟨Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.project_total ρ
    (S.update_total x Y),Initial.Orbit.idempotent _ _⟩

include hk in
theorem direct_fixed (Y : E) (hY : Initial.Orbit.project ρ Y = Y) :
    Initial.Orbit.project ρ (direct S H η K Y) = direct S H η K Y :=
  update_fixed S K ρ hk (grid S H) η Y hY

variable [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    {U : (ι → ℝ) → A → Mass F u}

theorem average_eq (hu : AnalyticAt ℝ U 0)
    (he : ∀ᶠ z in 𝓝 0, Initial.Orbit.project ρ (U z) = U z) :
    Center.average ρ (expand hn ψ U) = expand hn ψ U := by
  have hc : U =ᶠ[𝓝 0] Initial.Orbit.project ρ ∘ U := he.mono fun _ h => h.symm
  have hh := expand_congr hn ψ hu hc
  rw [expand_map hn ψ hu] at hh
  exact hh.symm

theorem color_eq {A₁ : Type} [Fintype A₁] {S₁ : Report.Step F u Δ σ m (A₁ ×
    Tag.Bits) Θ}
    (ρ₁ : Group3 →* Equiv.Perm A₁)
    (hm : S₁.mark = Tag.mark)
    {V : (ι → ℝ) → A₁ × Tag.Bits →
      Mass F u} (hv : AnalyticAt ℝ V 0)
    (he : ∀ᶠ z in 𝓝 0, Initial.Orbit.project (bits ρ₁) (V z) = V z) (i : Index n) :
    Mark.Orbit.project (colors S₁ (expand hn ψ V) i) = colors S₁ (expand hn ψ V) i := by
  have hh := congrFun (average_eq (bits ρ₁) hn ψ hv he) i
  rw [Center.average_apply] at hh
  rw [colors,hm,← Initial.Orbit.colors_project ρ₁,hh]


variable {y : (ι → ℝ) → Table.Map F.Tone} {r : Room F u η γ}

include hk in
theorem action_rows (hy : AnalyticAt ℝ y 0) (hy₀ : y 0 = S.op.base)
    (hu : AnalyticAt ℝ U 0) (h : Chart η P R) (g : Chart η Q R)
    (hr : Invariant F R) (hg : Signs F R) (hb : 1 < b)
    (hs : Substitute hn ψ S.op y r P)
    (hv : ∀ i, Mark.Orbit.project (colors S (expand hn ψ U) i) = colors S (expand hn ψ U) i)
    (ht : ∀ᶠ z in 𝓝 0, normalized ρ η (U z))
    (he : S.weights.Realizes K S.mark S.r) :
    expand hn ψ (direct S H η K ∘ U) -
      expand hn ψ (fun z => Initial.Orbit.project ρ (printedRow S H η (y z) (U z))) ∈
        letterKernel Q := by
  have hm := compare_sum S H hn ψ hy hy₀ hu h g hr hb hs hv (ht.mono fun _ h' => h'.1) he
  have hd := average_eq ρ hn ψ (direct_analytic S H hu η K)
    (ht.mono fun z hz => direct_fixed S H ρ K hk _ hz.2)
  have hp := average_mem g hg S.protect ρ hm
  rw [map_sub,hd] at hp
  have ha := expand_map hn ψ (printed_analytic S H hy hy₀ hu η) (Initial.Orbit.project ρ)
  rw [Function.comp_def] at ha
  rw [ha]
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
