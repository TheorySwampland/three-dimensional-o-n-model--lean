module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Double.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Ring.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Unchanged.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Supply
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Use the same calibrated contact sensor at both physical points. The terminal radii are fixed by the contact and its insertion window, independently of the requested accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Double

open Critical Filter Finset Real MeasureTheory NonGaussian Stress TreeJet WordJet PowerSeries
open Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Network
open Network.Flow.Mark (Book)
open Meet (PositiveScale)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m G B k s j r : ℕ} {ψ : RealTest} {e : Tag.Gain} {freq τ ζ α : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {β : Group3 →* Equiv.Perm A}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {l : Filter ℕ} {N : ℕ → ℕ}
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {P w : ℕ → ℝ} {R ρ : Spacing}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {C₀ C₁ C₂ b₁ L b₂ c H ξ μ : ℝ} {M : ℕ → F.Tone → ℝ}
local notation "Y₀" => fun j => shell m G (thickness 4 j)
local notation "mark₀" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x

variable (hc : Meet.Mixing.Interior K) (hf : Magnet.Correct ν ψ e freq τ)
    (hζ : 0 < ζ) (hr : Adjust.Geometry F b m G 1 B R ρ α)
    (hs : Exchange.Sensors ν ψ e freq τ hc (bits β) q l N)
    (hG : Growth ν ξ H)
    (hdata : Exchange.Inputs l N K (bits β) q U)
    (hμ : 0 ≤ μ) (hsrc : Contact.Sources ν K G
      (fun i (x : A × Tag.Bits) => ζ * Tag.mark i x) (bits β) q l F b P N α C₁ μ)
    (hex : Contact.Expenses K (fun j => shell m G (thickness 4 j))
      (fun i (x : A × Tag.Bits) => ζ * Tag.mark i x) q U l F b P N α C₁)
    (hend : Contact.Endpoints K (fun j => shell m G (thickness 4 j))
      (fun i (x : A × Tag.Bits) => ζ * Tag.mark i x) q l F b P N M α C₁ b₁ L b₂)

include hc hf hζ hr hs hG hdata hμ hsrc hex hend

set_option maxRecDepth 6144 in
set_option maxHeartbeats 5300000 in
theorem result (hw : Meet.PositiveScale l w) (hroom : Meet.Weight.Room l w P N) :
    Window l w U K mark₀ F b α hdata.baseline := by
  have hm := Nat.one_lt_cast.mp (F.period_gt.trans_eq hr.width_eq)
  obtain ⟨C,hC,hC',hist,_⟩ := Density.Unchanged.prices hc hf hζ hr hs hG hdata.base hex hend
  obtain ⟨γ,_,hu⟩ := Whitney.Mark.upper hist hG hμ hsrc
    hdata.consistent hdata.base hex hC'
  obtain ⟨Z,hZ,hmark⟩ := Expense.marker_bound mark₀
  intro B₀ σ hσ
  have hσ' := add_pos hσ zero_lt_one
  refine ⟨2*(σ+1),by linarith only [hσ],?_⟩
  filter_upwards [Meet.Weight.valid hC hw B₀,ranges (K := K) (g := G) (ε := α)
    hw hr.width_eq hr.short B₀ hσ',eventually_ge_atTop 1]
    with D hd hrange hD k R M₀ hR δ hδ H₀
  let θ := δ/6
  have hθ : 0 < θ := by unfold θ; positivity
  have hδ' : 6*θ = δ := by unfold θ; ring
  have hR' : 1 ≤ R := by omega
  have hR₀ := Nat.cast_pos (α := ℝ) |>.mpr hR'
  let ε := θ/(3*R)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : 3*ε*R = θ := by unfold ε; field_simp
  obtain ⟨v⟩ := Expense.price hG hm hε
  let τ₀ := tolerance M₀ R (Initial.fee v μ) H₀ θ
  obtain ⟨d₀,h₀⟩ := hu θ hθ k
  obtain ⟨d₁,h₁⟩ := (later_iff (l := l) (T := N) (f := fun s j =>
    Density.Pairing.Ring.Ready v hc (bits β) U 2 (Layout.budget m 2) s j (R*j) k θ τ₀)).mp
      (Density.Pairing.Ring.stages hdata.production hdata.internal hdata.respects hc hR'
        le_rfl le_rfl v k hθ τ₀)
  have ht := Whitney.Read.depth_top hw hD
  have ht' : Tendsto (fun s => R * Meet.depth w D s) l atTop :=
    tendsto_atTop.2 fun n => (ht.eventually_ge_atTop n).mono
      fun _ hs => hs.trans (Nat.le_mul_of_pos_left _ hR')
  filter_upwards [hd,hrange,hroom.graphs B₀,hroom.interior D,hw.large,
    (Real.tendsto_exp_atTop.comp hw.window_top).eventually_ge_atTop 16,
    h₀,h₁,hsrc.later hC',ht.eventually_ge_atTop d₀,ht.eventually_ge_atTop d₁,
    ht.eventually (Leaf.absorb hθ (4*μ*v.C)),ht.eventually (room hm hR'),
    ht'.eventually (Initial.late v 2 Z)]
    with s hs ht₀ hg htop hw' hw'' hs₀ hs₁ hs₂ hd₀ hd₁ hh hr₀ hl
    j t hsize x hx u hun p S i a z he ha hz c ha₀ ha₁ r hy₀ hy₁
  have hj := mem_Icc.mpr ⟨hs _ hsize,htop⟩
  have hp := hist t j (hs _ hsize) u hun
  have hn := hs₀ t (hsize.trans hg) j hj hd₀ x hx u hun
  obtain ⟨L₀,hL₀,Y,hY,hy,hsource⟩ := hs₂ t (hsize.trans hg) j hj
  have hb := hdata.baseline s (-(j:ℤ))
  have hbase := hdata.base s (-(j:ℤ))
  have htest := estimate (hdata.consistent s _) hbase hp hn (hsource u hun i)
  have hstage := hs₁ j (mem_Icc.mpr ⟨hd₁,htop⟩) hb x hx L₀ hL₀ Y hY
    (Expense.table_measured hb x (hbase S) hy)
  have hW := zero_le_one.trans hw'
  have hf := ht₀ t hsize u hun hp i
  have hfit := hr₀ _ hf
  obtain ⟨hu',hv'⟩ := locations hp i hR' he (reduced_le hσ' hW _) hfit
  exact reading (by have := hp.large'; omega) hR' hθ hδ' hε' hσ hW hw'' hh hμ
    (Expense.Marked.tagged β ζ) (zero_le_one.trans hZ) hmark hl hstage.1 htest
    (hp.upper i) hu' hv' ha hz he ha₀ ha₁ hy₀ hy₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Double
end
