module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Transport.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Transport.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Refinement

/-! Estimate the change of a full list by subtracting its two estimates against the same parent. Both estimates use the same sensors and the same price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport

open Exchange
open Critical Filter Finset Real MeasureTheory NonGaussian Stress TreeJet WordJet PowerSeries
open Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Meet.Mixing (mean)
open Meet.Weight (start)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m G B k s j : ℕ} {ψ : RealTest} {e : Tag.Gain} {freq τ ζ α : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {β : Group3 →* Equiv.Perm A}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {l : Filter ℕ} {N : ℕ → ℕ}
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {P : ℕ → ℝ} {R ρ : Spacing}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {C₀ C₁ C₂ b₁ L b₂ c H : ℝ} {M : ℕ → F.Tone → ℝ}
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x
local notation "p₀" => Profile.sample (fun i => Survey.panel K ((Y) i) mark) U

open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
variable [Nonempty A]

variable {ξ C : ℝ}

omit [DecidableEq κ] in
set_option maxHeartbeats 5300000 in
set_option maxRecDepth 6300 in
theorem uniform (ha : Equator.Window.Ramp.Budget.Plan.Scale.Growth ν ξ C)
    (hc : Meet.Mixing.Interior K) (hf : Magnet.Correct ν ψ e freq τ) (hζ : 0 < ζ)
    (hr : Adjust.Geometry F b m G 1 B R ρ α)
    (hs : Sensors ν ψ e freq τ hc (bits β) q l N)
    (hdata : Exchange.Inputs l N K (bits β) q U)
    (hH : 1 ≤ H) (hword : Scores K G mark q l N H)
    (hfee : Fees K G mark q U l N) (k : ℕ) :
    ∃ D ≥ (1:ℝ), ∃ σ > (0:ℝ), ∃ b₀ ≥ (1:ℝ), ∀ᶠ s in l,
    ∀ t : F.Tone, ∀ j ∈ Ico (Meet.Weight.start D (F.size t)) (N s),
    ∀ x, ‖x‖ ≤ 1 → ∀ w, Ready α t j w → ∀ v,
      Position K G (j+1) ρ (marks b t (j+1) w) v →
      testNorm k 1 (Contact.probe b p₀ s (j+1) t x w - p₀ s (j+1) v x)
        ≤ 2*(exp (-(4*σ)*j) * b₀^(w.card+1)) := by
  have hm := Nat.one_lt_cast.mp (F.period_gt.trans_eq hr.width_eq)
  obtain ⟨a,hM,d₁,hrd⟩ := Exchange.Window.sensors ha.free hc hf hζ hm hr.index hs hdata.base
  have h₀ := Leaf.charge_pos one_pos
  obtain ⟨H₀,hd,hrel,Z,hZ,hz,r,price,σ,hcap,hu⟩ := Exchange.Window.choose hc hm ha h₀
    (bits β) mark k ρ a H H
  obtain ⟨d₂,hcontext⟩ := Exchange.Window.resources (t := r) hdata.production hc hdata.respects
    hdata.internal hdata.forward hdata.shifted price
  obtain ⟨d₃,hwords⟩ := panel hfee hdata.base hH hword hdata.consistent r
  obtain ⟨D₁,hD₁,hrec⟩ := Exchange.Window.records hc hr
  obtain ⟨D₂,_,hgeom⟩ := hr.depth hc
  obtain ⟨D,hD,hv⟩ := Contact.enlarge (F := F)
    (hu.and (eventually_ge_atTop (max (max d₁ d₂) d₃))) (hD₁.trans (le_max_left D₁ D₂))
  refine ⟨D,hD₁.trans ((le_max_left ..).trans hD),r.decay/16,
    div_pos r.decay_pos (by norm_num),5*Assembly.base k H H,Assembly.enough ..,?_⟩
  filter_upwards [hrd,hcontext,hwords] with s hs' hct ht t j hj x hx w hw v hz'
  obtain ⟨hl,hj'⟩ := mem_Ico.mp hj
  obtain ⟨⟨pay,hproj⟩,hmin⟩ := hv t j hl
  have h₁' := (Layer.later (F.size_nonneg t) ((le_max_left ..).trans hD)).trans hl
  have h₂' := (Layer.later (F.size_nonneg t) ((le_max_right ..).trans hD)).trans hl
  have hsch := (hgeom t (j+1) (h₂'.trans (Nat.le_succ _))).1.schedule
  have h := ht j (mem_Icc.mpr ⟨by omega,hj'.le⟩) _ (hrec t j h₁' w hw) x hx
  have h' := ht (j+1) (mem_Icc.mpr ⟨by omega,hj'⟩)
    _ (hrec t (j+1) (h₁'.trans (Nat.le_succ _)) w (Contact.ready_next hw)) x hx
  have h'' := ht (j+1) (mem_Icc.mpr ⟨by omega,hj'⟩) _ hz'.record x hx
  let base := hdata.baseline s (-((j+1:ℕ):ℤ))
  obtain ⟨V,hV,W,hW,hQ,hread⟩ := hs' j (mem_Ico.mpr ⟨by omega,hj'⟩) base x
  obtain ⟨hav,htests⟩ := hct (j+1) (mem_Icc.mpr ⟨by omega,hj'⟩)
  have ctx := htests base x hx
  have stage := hav base x hx V hV W hW hQ
  have hy := Assembly.word (price := price) hr base (hdata.baseline s (-(j:ℤ))) hsch hw
    h h' ctx pay ha (zero_le_one.trans hM) hH hH h₀ hZ hz hd hrel hcap hread stage
    (hproj V _ stage ctx.stable)
  have hy' := parent (price := price) (alignment hr h.record hz' hw) base
    (hdata.baseline s (-(j:ℤ))) h h'' ctx pay ha (zero_le_one.trans hM) hH hH h₀ hZ hz hd
    hrel hcap hread stage (hproj V _ stage ctx.stable)
  rw [← neg_sub,map_neg_eq_map] at hy
  rw [two_mul]
  exact (WordJet.Refine.triangle ..).trans (add_le_add hy hy')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport
end
