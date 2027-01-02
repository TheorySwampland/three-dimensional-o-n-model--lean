module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Result

/-! Obtain the two measured exterior prices at one observation of the true layer. Both graph thresholds are chosen before the subsequent demand for exponential accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired

open Critical Filter Finset Real MeasureTheory NonGaussian Stress TreeJet WordJet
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
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m G B : ℕ} {ψ : RealTest} {e : Tag.Gain} {freq τ ζ α : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {β : Group3 →* Equiv.Perm A}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {l : Filter ℕ} {N : ℕ → ℕ}
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {P w : ℕ → ℝ} {R ρ : Spacing}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {C₁ b₁ L b₂ H ξ : ℝ} {M : ℕ → F.Tone → ℝ}
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x

set_option maxHeartbeats 3500000 in
theorem result (hν : IsFreeBoundaryState betaChi ν) (hw : PositiveScale l w)
    (ht : Meet.Weight.Room l w P N)
    (hc : Meet.Mixing.Interior K) (hf : Magnet.Correct ν ψ e freq τ)
    (hζ : 0 < ζ) (hr : Adjust.Geometry F b m G 1 B R ρ α)
    (hs : Exchange.Sensors ν ψ e freq τ hc (bits β) q l N)
    (hG : Growth ν ξ H) (hdata : Exchange.Inputs l N K (bits β) q U)
    (hmark : Expense.Marked (bits β) mark)
    (hex : Contact.Expenses K (fun k => shell m G (thickness 4 k))
      (fun i (y : A × Tag.Bits) => ζ * Tag.mark i y) q U l F b P N α C₁)
    (hend : Contact.Endpoints K (fun k => shell m G (thickness 4 k))
      (fun i (y : A × Tag.Bits) => ζ * Tag.mark i y) q l F b P N M α C₁ b₁ L b₂) :
    ∃ H₀ ≥ (3:ℝ), ∃ A₀ ≥ (1:ℝ), Ready l w hc mark hdata.baseline F b G α H₀ A₀ := by
  have hm := Nat.one_lt_cast.mp (F.period_gt.trans_eq hr.width_eq)
  obtain ⟨H₀,hH₀,ha⟩ := available hν hf hζ hG hm hc hdata hmark hs
    (.of_forall fun _ => le_rfl)
  obtain ⟨C,hC,A₀,hA₀,hstable⟩ := Still.result hc hf hζ hr hs hG hdata hex hend
  obtain ⟨C',hC',hrecord⟩ := Exchange.Window.records hc hr
  refine ⟨H₀,hH₀,A₀,hA₀,?_⟩
  intro J₀
  filter_upwards [Meet.Weight.valid hC hw J₀,Meet.Weight.valid hC' hw J₀,
    eventually_ge_atTop 1] with D h₁ h₂ hD
  intro c hc₀ n k p ε hε E hE
  obtain ⟨u,hu⟩ := (later_iff (f := fun s j => ∀ x, ‖x‖ ≤ 1 →
    Input hc mark (hdata.baseline s (-(j:ℤ))) x c n k p ε A₀ H₀ E)).mp (ha c hc₀ n k p ε hε A₀ hA₀ E hE)
  obtain ⟨v,hv⟩ := hstable k (budget m c) ε hε.1 (demand A₀ E p)
  have hj := Whitney.Read.depth_top hw hD
  filter_upwards [hu,hv,h₁,h₂,ht.graphs J₀,ht.interior D,
    hj.eventually_ge_atTop u,hj.eventually_ge_atTop v] with s hu hv h₁ h₂ hP hN h₃ h₄
  intro j t hsize x hx z hz
  exact ⟨hu j (mem_Icc.mpr ⟨h₃,hN⟩) x hx,hrecord t j (h₂ _ hsize) z hz,
    hv t (hsize.trans hP) j (mem_Icc.mpr ⟨h₁ _ hsize,hN⟩) h₄ x hx z hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired
end
