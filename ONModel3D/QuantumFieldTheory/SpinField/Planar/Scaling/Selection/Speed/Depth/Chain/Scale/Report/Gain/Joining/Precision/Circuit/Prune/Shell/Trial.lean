module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Shell.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Shell.Payment

/-! The earlier finite-support argument also certifies the nested annular tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open MeasureTheory Filter Reference StatisticalMechanics NonGaussian Carrier
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open History (Stage Disclosure)
open Passage.Cover (Canonical)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m N L : ℕ} {κ η χ c fee C : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} {s : List (Stage (Word A m × U))}
    {t : Balance.Track A r J b G} {P : Seed.Single.Pair ν m s.length η χ c}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}

open Critical
open Equator.Rigid (normalizedLaw)
open Translation (Tilt Weights)
open Translation.Placement (Outer Decoder Index)
open Reading (Panel groupedReader)
open Meet.Restart (Tight)
open Spectrum (Base)
open Shield.Frontier.Letter
open Real (exp)
open Selection.Letter.Packet.Field.Radial (System)
open Physical.Stationary.Measured (UpperSeries LowerSeries)
open Physical.TreeLaw (Marginals)
open Depth.Radial.Magnetic.Word.Restore

variable {v : LatticeFamily} {F : RealTest} {Q : FieldLaw 2} {Δ : ℝ}

open Shield.Cascade.Placement (BufferPayable)
open Shield.Raw.Gate (one_alarm low_rate)
open Translation.Placement (install tests bundle)
open Recovery.Smooth.Exterior.Ball (values)
open Spherical.Atlas (Resolution)

variable {T₁ H θ C₁ γ : ℝ} {k : ℕ}
    (f : Funding hν t s P hc L κ C fee)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
theorem Funding.buffer_words (hS : IsRawField v) (hf : F ≠ 0) (hq : Q ∈ clusterLaws ν v F)
    (sy : System Q Δ) {α ν₁ : ℝ} (hν₁ : 0 < ν₁)
    (sc : Product.Scheme P.menu H T₁ θ) (hs₀ : sc.Budget (Product.strength ν₁) α)
    (pay : BufferPayable hν Q Δ m k χ (Product.strength ν₁) H T₁ θ α C₁ γ) :
    f.BufferWords v F Q Δ k T₁ (f.testFloor H T₁ ν₁) (T₁*(2*Product.reserve T₁ ν₁)) C₁ γ α := by
  intro E _ _ l N R q₀ β e q y scale V₀ W w vis _ hj hW σ D₀ M₀ δ D τ T
    hD₀ z h ht hdis hcan hb d b₀ y₀ r₀ hprice hprice₂ hexp hu hl U₁ hw Φ w₀
    hguide hjoint hτ K₀ C₀ hk hsup hC X M hM hχ
  have hm := P.menu.positive
  have hΔ := sy.covariance
  have hP : Recovery.Layer.Match.Sphere.Positive Q Δ :=
    Recovery.Layer.Match.Sphere.positive hν hS hf hq hΔ
  have hμ := (Selection.Letter.Packet.Field.Plane.source sy hν hS hf hq).2
  let grid : Resolution := ⟨1,2,0,one_pos,one_lt_two⟩
  let reg := Domain.rectangle Q W Δ m vis.probes.final grid (fun n => reach m (D₀*n) M₀)
  have hc₀ := z.charted vis grid
  have he : reg.adjust hc₀.zone = z.outer := by
    funext n i hi ho
    exact False.elim (ho ((z.zone n) ▸ hi))
  obtain ⟨B,hB,hsize⟩ := reach_volume m D₀ M₀
  have hs := reach_tendsto hm hD₀ M₀
  obtain ⟨a,y₁,ha₀,hy₀⟩ := vis.charted reg σ hS hf hq hj hm sy hW hs h ht hc₀
  have hp := f.paid_panel e ha₀ vis.kernel hprice hexp
    (by rw [he]; exact hu) (by rw [he]; exact hl)
  have hbase (n : ℕ) : (T n).base = (install (reg.adjust hc₀.zone n)).draw (normalizedLaw Q) := by
    rw [reg.install_adjust hc₀.zone n,hc₀.base]
  have hdecode : ∀ n z hz ho, (reg.adjust hc₀.zone n z hz ho).decoder =
      bundle Δ m vis.probes.final := fun n z hz ho => reg.decode n z ((hc₀.zone n) ▸ hz) ho
  obtain ⟨h₁,h₂⟩ := hp.checks t vis.probes.last hdecode hbase Prod.snd a
  obtain ⟨hs',hm'⟩ := f.payments e (.of_forall fun _ => tendsto_id)
    ha₀ vis.kernel hdis hcan hb h₁ h₂
  have hden := f.density_at e vis reg σ hc₀ h ht hS hΔ hP hf hq hj hm hμ hk hW
    (by rw [he]; exact hsup) hC
  refine f.buffer_panel (y := y) hν₁ e sc hs₀ pay hW hs vis.probes.last hdecode hbase ha₀
    vis.kernel hdis hcan hb h₁ hprice₂ hexp (by rw [he]; exact hu) ?_
  refine Profile.interior_words (x := y) (a := f.rates)
    (u := Pixels.samples a σ h ht (fun n => reach m (D₀*n) M₀) Prod.snd)
    (y := y₁) e.lift vis.kernel hdis ha₀.rotations hS hf hq
    (Reading.grouped_tight hW Δ m) (reg.placement hc₀.zone hs hW hc₀.base)
    h hB ?_ hw hguide hjoint hτ ht ha₀.prior
    (Pixels.zones a σ h ht (fun n => reach m (D₀*n) M₀) Prod.snd)
    (Pixels.prices a σ h ht (fun n => reach m (D₀*n) M₀) Prod.snd)
    f.uniform ha₀.boxes ha₀.axis hs' (hden a y₁ ha₀ hy₀) hm' f.positive (by rw [vis.kernel]; exact f.paid)
    (by exact_mod_cast (show 1 < width m by unfold width; omega)) hM hχ
  exact hsize.mono fun n hn => by rw [z.zone]; exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
