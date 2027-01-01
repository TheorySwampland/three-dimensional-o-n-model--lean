module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Jet.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Substitute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Limit

/-! The physical high-panel replacement holds on the whole normal predual at every finite order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot Filter
open Eliminate (low)
open Letter.Period.Magnetic
open scoped Classical Topology

variable {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η) (hd : 3 ≤ d)

local notation "W" => Table.Map X.F.Tone
local notation "E" => Mass X.F u


open Initial.Window (shrink)
open Letter.Period.Magnetic.Recovery
open Letter.Period.Magnetic.Recovery.Full (compress)
open Letter.Period.Magnetic.Germ (formal specialize)
open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)
open MvPowerSeries

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M n : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (h : Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3) (s : Spectrum Q Δ) (k : ℕ)
    {y : (ι → ℝ) → Table.Map X.F.Tone} (hy : AnalyticAt ℝ y 0) (hy₀ : y 0 = X.base)

local notation "B" => (X.replacement h s k)
local notation "L" => (X.lower ht)
local notation "x" => (X.origin hd ∘ y)
local notation "o" => (X.plain hd)
local notation "A" => (Fin 2 → E)


theorem tilt_initial (Y : A) (c : Fin 2) (l : ℕ) (O : Family) (v : W) :
    X.viewNew v O (shrink X.h l (X.T hd (Y c))) =
      X.m.a^count O.2 * pairing X.h.fit.one X.h.upper η O o (X.origin hd v)
        (shrink L l (Y c)) := by
  rw [T,shrink_tilt (X.one_le hd) X.h L]
  exact (X.paired_at hd v O _).trans (by rw [X.old_view])

theorem tilt_projected (Y : A) (c : Fin 2) (l : ℕ) (O : Family) :
    ∀ᶠ v in 𝓝 X.base,
    X.viewNew v O (compress B c l v (fun i => X.T hd (Y i))) =
      X.m.a^count O.2 * pairing X.h.fit.one X.h.upper η O o (X.origin hd v)
        ((L).replacement X.c o k l c (X.origin hd v) Y) := by
  filter_upwards [X.ordinary_factor hd,X.ordinary_denominator hd h ht,
    X.old_projection hd L k l c] with v hf hw ho
  change X.viewNew v O (X.compressed v h k c l (fun i => X.T hd (Y i))) = _
  rw [X.compressed_at hd v h ht k hw hf,X.paired_at,X.old_view,ho]

theorem dense_project (Y : A) (hY : Mark.Orbit.project Y = Y) :
    ∃ J : ℕ → A, Tendsto (fun m i => X.T hd (Mark.Orbit.project (J m) i)) atTop (𝓝 Y) := by
  let J := fun m i => cutoff (X.one_le hd) m (Y i)
  have hh : Tendsto (fun m i => X.T hd (J m i)) atTop (𝓝 Y) :=
    tendsto_pi_nhds.mpr fun i => tilt_limit (X.one_le hd) (Y i)
  have hh' := (Mark.Orbit.project.continuous.tendsto Y).comp hh
  rw [hY] at hh'
  exact ⟨J,hh'.congr (fun m => project_tilt (X.one_le hd) η (J m))⟩

variable {O : Family} {l : ℕ} {c : Fin 2}
    (hs : Full.Physical.Samples (X.lower ht) X.c (X.plain hd) (X.origin hd ∘ y) Z M k O c l)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
include hn hy hy₀ hs

theorem tilt_jet (Y : A) (hY : Mark.Orbit.project Y = Y) :
    specialize ψ (formal (fun z => X.viewNew (y z) O (shrink X.h l (X.T hd (Y c))))) =
      specialize ψ (formal (fun z =>
        X.viewNew (y z) O (compress B c l (y z) (fun i => X.T hd (Y i))))) := by
  have hx := (X.origin_analytic hd (y 0)).comp hy
  have hx₀ : x 0 = X.F.slice o η.width := by rw [Function.comp_apply,hy₀,X.origin_base]
  have hp := hs.fixed hn ψ (X.window s hd h ht) hx hx₀ Y hY
  have hv := hy.continuousAt.tendsto
  rw [hy₀] at hv
  have he := hv.eventually (X.tilt_projected hd h ht s k Y c l O)
  have ha := (pairing_analytic X.h.fit.one X.h.upper η O o _).comp hx
  have hb := ((L).replacement_analytic X.c o (X.window s hd h ht) k l c).comp_of_eq hx hx₀
  have hg := analytic_apply ha (analyticAt_const (v := shrink L l (Y c)))
  have hq := analytic_apply ha (analytic_apply hb (analyticAt_const (v := Y)))
  simp only [Function.comp_apply] at hg hq
  simp_rw [X.tilt_initial hd ht Y c l O]
  rw [Letter.Period.Magnetic.Germ.congr he,Letter.Period.Magnetic.Germ.formal_mul
    (analyticAt_const (v := X.m.a^count O.2)) hg,Letter.Period.Magnetic.Germ.formal_mul
    (analyticAt_const (v := X.m.a^count O.2)) hq,map_mul,map_mul]
  exact congrArg (_ * ·) hp

theorem projected_jet (Y : A) (hY : Mark.Orbit.project Y = Y) :
    specialize ψ (formal (fun z => X.viewNew (y z) O (shrink X.h l (Y c)))) =
      specialize ψ (formal (fun z => X.viewNew (y z) O (compress B c l (y z) Y))) := by
  obtain ⟨J,hz⟩ := X.dense_project hd Y hY
  have ho : AnalyticAt ℝ (fun z => X.viewNew (y z) O) 0 :=
    (pairing_analytic X.h.fit.one X.h.upper η O X.o _).comp hy
  have hr : AnalyticAt ℝ (fun z => compress B c l (y z)) 0 :=
    (Full.compress_analytic B c l).comp_of_eq hy hy₀
  let f := (shrink X.h l).comp (ContinuousLinearMap.proj c : A →L[ℝ] E)
  have ha := analytic_comp ho (analyticAt_const (v := f))
  have hb := analytic_comp ho hr
  have he := Full.extend_limit hn ψ ha hb hz
  simp only [ContinuousLinearMap.comp_apply,f,ContinuousLinearMap.proj_apply] at he
  refine he fun m => ?_
  exact X.tilt_jet hd hn ψ h ht s k hy hy₀ hs (Mark.Orbit.project (J m))
    (Mark.Orbit.idempotent (J m))

omit hs in
theorem jet_substitute (hr : ∀ O, Mark.Book.Remote X.F O → ∀ c l,
    Full.Physical.Samples L X.c o x Z M k O c l) :
    Full.Substitute hn ψ B y X.h
      (exteriorRead hn ψ X.h.fit.one X.h.upper η X.o y) := by
  intro O hO Y hY c l
  have ho := (pairing_analytic X.h.fit.one X.h.upper η O X.o _).comp hy
  have hp := (Full.compress_analytic B c l).comp_of_eq hy hy₀
  rw [exteriorRead,Full.probe_apply hn ψ ho hp,Full.pair_sum]
  refine Finset.sum_congr rfl fun j _ => congrArg (· * basis n j) ?_
  rw [Full.test_expand hn ψ ho]
  exact X.projected_jet hd hn ψ h ht s k hy hy₀ (hr O hO c l) (Y j) (hY j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
