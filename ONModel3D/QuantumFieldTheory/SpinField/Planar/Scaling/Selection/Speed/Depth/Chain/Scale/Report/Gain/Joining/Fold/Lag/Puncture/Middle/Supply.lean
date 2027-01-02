module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Inner.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Prices
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Color
import Mathlib.Tactic.Positivity

/-! Fund both the original exterior and the smaller ring with one actual magnetic sample. The uniform word factor is independent of the derivative and cutoff parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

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
set_option maxHeartbeats 5200000 in
theorem supply (hstrip : Strip.Estimates l N K U) :
    ∃ C ≥ (1:ℝ), ∃ J ≥ (1:ℝ), Whitney.Mark.History K G F b α C ∧
      Estimate l N U K G mark₀ F b P α q hdata.baseline C J := by
  have hm := Nat.one_lt_cast.mp (F.period_gt.trans_eq hr.width_eq)
  obtain ⟨C,hC,hC',hist,J,hJ,hjoint⟩ :=
    Density.Unchanged.prices hc hf hζ hr hs hG hdata.base hex hend
  obtain ⟨A₀,_,hprice⟩ :=
    unit_prices hG hμ hsrc hdata.consistent hdata.base hex hC' hist
  have hp := rates hist hJ hjoint hprice (le_max_left A₀ (1+J)) (le_max_right ..)
  obtain ⟨γ,_,hu⟩ := Whitney.Mark.upper hist hG hμ hsrc
    hdata.consistent hdata.base hex hC'
  refine ⟨C,hC,J,hJ,hist,?_⟩
  intro k R D hR δ hδ H₀
  let B₀ := Density.Replacement.budget m R
  have hB : TreeJet.Layout.budget m 1 ≤ B₀ := le_max_left ..
  have hε : 0 < δ/20 := by positivity
  obtain ⟨a,_,d₀,h₀⟩ := Density.Replacement.broad hdata.production.broad m R k
  obtain ⟨n,hn,hclip⟩ := Density.Replacement.middle k hδ a (max (a+2) H₀) ((D:ℝ)+1)
  obtain ⟨d₁,h₁⟩ := hp.ready hstrip hdata.production.broad B₀ 1 k (D+2) 1
  obtain ⟨d₂,h₂⟩ := hu (δ/20) hε k
  obtain ⟨d₃,h₃⟩ := hjoint k (2*n) (by omega) (δ/20) hε
  obtain ⟨d₄,h₄⟩ := Inner.result hG hm hc hdata.production hdata.internal hdata.respects
    (Expense.Marked.tagged β ζ) G μ k (2*n) hε
  obtain ⟨d₅,h₅⟩ := eventually_atTop.mp ((record hm hc (le_max_right G 16)).and
    ((Leaf.absorb hε (2*(k+1:ℝ))).and (Leaf.absorb one_pos (2*(k+1:ℝ)))))
  refine ⟨4+d₀+d₁+d₂+d₃+d₄+d₅,?_⟩
  filter_upwards [h₀,h₁,h₂,h₃,h₄,hsrc.later hC'] with s h₀ h₁ h₂ h₃ h₄ hs'
    t hsize j hj hj' x y hx u hu p S hh V hV W hW σ hσ R₀ hl hz₀ hz₁ hv₀ h c hv hd r hz
  have hj₀ := (mem_Icc.mp hj).2
  have hb := hdata.baseline s (-(j:ℤ))
  have hco : Consistent U s (-(j:ℤ)) := hdata.consistent s _
  have he := hdata.base s (-(j:ℤ))
  have hS : S ⊆ box (Probe.size B₀ j) := Density.Replacement.domain m R j
  have hq := h₀ j (mem_Icc.mpr ⟨by omega,hj₀⟩) hb x hx
  obtain ⟨hv',h₁⟩ := h₁ t hsize j hj (by omega) x hx u hu
  obtain ⟨E,hE,hrule⟩ := h₁ hb S hS
  have hn₀ := h₂ t hsize j hj (by omega) x hx u hu
  obtain ⟨hb₁,hcost⟩ := h₃ t hsize j hj (by omega) x hx u hu
  obtain ⟨L₀,hL₀,P₀,hP,hd₀,hs₀⟩ := hs' t hsize j hj
  have hins := h₄ j (mem_Icc.mpr ⟨by omega,hj₀⟩) hb hco _ he L₀ hL₀ P₀ hP hd₀ x hx
  obtain ⟨hrecord,hk,hk'⟩ := h₅ j (by omega)
  have hsmall (i : Index p) : Expense.Record K (max G 16) j [reduced σ W (p.get i)] :=
    hrecord _ (hv'.1.position i).center_le (hv₀ i)
  have hraw := here hb h hv V x y hco he hh hV hv' hrule hB hS hE hσ hW hd hz
    (by omega) (by omega : 1 ≤ n) hδ hk hJ hl hb₁ hcost hn₀ (place hv'.1 R hR) hsmall
    (fun i => hins p i σ W hσ hW (hsmall i) (hs₀ u hu i))
  refine Raw.clip (le_max_right (a+2) H₀) hraw (by omega) hz₀ ?_ ?_
  · intro I _ T f Z hZ hf
    exact hclip j _ (one_le_exp_iff.mpr hz₀) (exp_le_exp.mpr hz₁) _ T f Z hq hZ hf
  exact (fourth hq (Density.Replacement.positive hb he) hh (TreeJet.Adjust.probability hb x he S)
    hv hV hk').mono (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
