module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Response.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Response.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Collection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Threshold
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Obtain the distant bounds with a common positive power and cost fixed before the spatial cutoff and the physical depth multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap

open Critical Filter Finset Real MeasureTheory NonGaussian Stress TreeJet WordJet PowerSeries
open Reference Asymptotics
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open StatisticalMechanics (move)
open Relay.Truncate (cut)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Network
open Network.Flow.Mark (Book)
open Meet (PositiveScale window depth)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m G B k s j r : ℕ} {ψ : RealTest} {e : Tag.Gain} {freq τ ζ α : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {β : Group3 →* Equiv.Perm A}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {l : Filter ℕ} {N : ℕ → ℕ}
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {P w : ℕ → ℝ} {R ρ : Spacing}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {d : ℕ → X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A × Tag.Bits) → Direction}
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {C₀ C₁ C₂ b₁ L b₂ c H ξ μ : ℝ} {M : ℕ → F.Tone → ℝ}
local notation "Y₀" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x

variable (hc : Meet.Mixing.Interior K) (hf : Magnet.Correct ν ψ e freq τ)
    (hζ : 0 < ζ) (hr : Adjust.Geometry F b m G 1 B R ρ α)
    (hs : Exchange.Sensors ν ψ e freq τ hc (bits β) q l N)
    (hG : Growth ν ξ H)
    (hdata : Exchange.Inputs l N K (bits β) q U)
    (hex : Contact.Expenses K (fun k => shell m G (thickness 4 k))
      (fun i (y : A × Tag.Bits) => ζ * Tag.mark i y) q U l F b P N α C₁)
    (hend : Contact.Endpoints K (fun k => shell m G (thickness 4 k))
      (fun i (y : A × Tag.Bits) => ζ * Tag.mark i y) q l F b P N M α C₁ b₁ L b₂)

include hc hf hζ hr hs hG hdata hex hend


variable [Nonempty A]

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8192 in
theorem far (hν : IsFreeBoundaryState betaChi ν) (hw : PositiveScale l w)
    (hroom : Meet.Weight.Room l w P N)
    (hC₁ : 1 ≤ C₁) (hB : 1 ≤ b₁) (hL : 0 ≤ L)
    (hmark : Expense.Marked (bits β) mark) (hq : ∀ s n, Homogeneous (q s n))
    (hv : ∀ k r : ℕ, 2 ≤ r → ∀ ε > (0:ℝ), ∀ᶠ z in late l N,
      ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      Potential.Posterior.Envelope (q z.1 (-(z.2:ℤ))) k (2*r)
        (exp (ε*z.2)) (V z.1 z.2 x y))
    (hrel : Puncture.Released l w U V K G mark F b α)
    (hsc : Projection.Scalar hν hc l w U V) :
    Puncture.Far l w U V K (TreeJet.Entry.thin m G) mark F b α := by
  have hm := Nat.one_lt_cast.mp (F.period_gt.trans_eq hr.width_eq)
  have hα := (mul_pos zero_lt_two ρ.property).trans_le hr.spread
  obtain ⟨Z,hZ,hlen⟩ := Magnetic.Word.Geometry.length hα F
  obtain ⟨C₀,hC₀,J,hJ,hrep⟩ := Density.Replacement.far hc hf hζ hr hs hG hdata hex hend
  obtain ⟨C₂,hC₂,hrec⟩ := Exchange.Window.records hc hr
  obtain ⟨A₀,hA₀,hout⟩ := Density.Outward.result hν hf hζ hG hm hc hdata hmark hs
    (.of_forall fun _ => le_rfl)
  let K₀ := Survey.allowance b₁ L
  have hK₀ : 1 ≤ K₀ := (by linarith only [hB] : 1 ≤ 2*b₁).trans (Survey.enough hB hL)
  intro k B₀ G₀ M₀
  let X₀ := Z*B₀+1
  have hX₀ : 1 ≤ X₀ := le_add_of_nonneg_left (mul_nonneg
    (zero_le_one.trans hZ) (Nat.cast_nonneg _))
  let E := Fee.total J K₀ X₀
  have hE := Fee.total_le hJ hK₀ hX₀
  obtain ⟨r,hr'⟩ := exists_nat_ge ((M₀:ℝ)+E+1)
  refine ⟨Gap.exponent k,Gap.exponent_pos k,E,hE,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with γ hγ
  filter_upwards [eventually_ge_atTop 1,Meet.Weight.valid hC₀ hw B₀,
    Meet.Weight.valid hC₁ hw B₀,Meet.Weight.valid hC₂ hw B₀,hrel B₀]
    with D hD h₀ h₁ h₂ hrel
  let ε := Fee.small D
  have he := Fee.small_mem D
  have htime := Fee.visiting hw hroom hD
  have ht := Whitney.Read.depth_top hw hD
  have hcost : 0 ≤ Locality.ceiling A₀ J := by unfold Locality.ceiling; positivity
  obtain ⟨N₀,hN,hproj⟩ := Projection.reach hν hm hw hroom hdata.production hsc k
    (Nat.cast_nonneg G₀) he (Nat.cast_nonneg r) hcost hJ
  obtain ⟨C,hC,σ,hσ,Z₀,hZ₀,ha⟩ := hproj.exists
  obtain ⟨d,hd,d₀,hre⟩ := hrep k ε he.1 σ hσ C r
  obtain ⟨D₀,_,hreg⟩ := Response.register hdata hex hend hB hL k he.1
  obtain ⟨d₁,hd₁,hret⟩ := Response.visit hdata hq k C hσ (2*A₀+1) r
  have hfore := hout C hC k ε he (Z₀+A₀+1) (by positivity)
  filter_upwards [h₀,h₁,h₂,hrel k C r,hroom.graphs B₀,hroom.interior D,
    Fee.time hw hD,Fee.gap hw hγ k,Locality.radius hw hE m,ht.eventually_ge_atTop 2,
    ht.eventually_ge_atTop d₀,ht.eventually (Density.Outward.enough hm C),
    (tendsto_exp_atTop.comp hw.window_top).eventually_ge_atTop D₀,
    htime.eventually hret,htime.eventually hfore,htime.eventually (hv k d hd (σ/2) (half_pos hσ)),
    htime.eventually (hv k d₁ hd₁ (σ/2) (half_pos hσ)),ha D hD,hreg,hre]
    with s hl₀ hl₁ hl₂ ho hp hu ⟨hwin,hup,hsmall⟩ hgap hrad hj hj' hwide hprice
      hret hfore henv henv₁ hreach hreg hre j t hsize x y hx hy u hready p T R₀ c hfar hpos
  have hsize' := hsize.trans hp
  have hrecord := hrec t j (hl₂ _ hsize) u hready
  have hscale : Fee.Scale j p.length M₀ r J K₀ X₀ (window w s) ε :=
    ⟨hJ,hK₀,hX₀,hj,hwin,hup,hsmall,Fee.length hwin hZ hsize (hlen t j u hready),hr'⟩
  obtain ⟨hword,hpair⟩ := hreg t hsize' j (mem_Icc.mpr ⟨hl₁ _ hsize,hu⟩) x hx u hready
  have hR : 1 ≤ R₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ F.period_gt.le)
    (one_le_exp_iff.mpr (mul_nonneg (zero_le_one.trans hE) (zero_le_one.trans hwin)))
  have hstart : (Locality.start m j:ℝ) ≤ R₀ := by
    change _ ≤ F.period^j * exp (E*window w s)
    rw [hr.width_eq]
    exact hrad j
  have hdist : (200:ℝ)^(2*(k+1))*R₀ ≤ ‖c‖ :=
    (mul_le_mul_of_nonneg_right hgap (zero_le_one.trans hR)).trans
      ((mul_comm _ _).trans_le hfar)
  refine Response.both (hdata.baseline s (-(j:ℤ))) (hdata.consistent s (-(j:ℤ)))
    (V s j) x y hc hx hy hN hC hA₀ he hscale hrecord hwide hreach (hfore x hx)
    (hret x hx _ (henv₁ x hx y hy)) hpair hprice hword hR hstart hdist hpos
    (fun h hz => ho t hsize x y hx hy u hready h hz) ?_
  intro h hz
  exact hre t hsize' j (mem_Icc.mpr ⟨hl₀ _ hsize,hu⟩) hj' x hx u hready hrecord
    (hq s _) h T.legs hz _ (henv x hx y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap
end
