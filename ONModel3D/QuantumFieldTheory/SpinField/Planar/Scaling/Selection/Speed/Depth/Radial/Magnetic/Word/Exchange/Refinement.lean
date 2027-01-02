module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Collection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every large ready word at neighboring depths uses the same retained interval, the same clipping threshold and a genuine pair of successive physical sensors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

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

set_option maxHeartbeats 5400000 in
set_option maxRecDepth 5500 in
theorem refinement (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (hf : Magnet.Correct ν ψ e freq τ) (hζ : 0 < ζ)
    (hr : Adjust.Geometry F b m G 1 B R ρ α)
    (hs : Sensors ν ψ e freq τ hc (bits β) q l N)
    (hK : Respects (bits β) K)
    (hb : ∀ s n, Baseline U s n) (hcons : ∀ s n, Consistent U s n)
    (he : ∀ s n S, Profile.base ∘ Profile.test U s n (S := S) = mean (q s n) S)
    (hp : Production l N K U) (hi : Expense.Internal l N (bits β) U)
    (hfw : Exchange.Forward l N K U) (hsh : Exchange.Shifted l N U)
    (hex : Contact.Expenses K Y mark q U l F b P N α C₁)
    (hend : Contact.Endpoints K Y mark q l F b P N M α C₂ b₁ L b₂)
    (h₁ : 1 ≤ b₁) (k : ℕ) :
    ∃ D ≥ (1:ℝ), ∃ σ > (0:ℝ), ∃ b₀ ≥ (1:ℝ), ∀ᶠ s in l,
    ∀ t : F.Tone, F.size t ≤ P s → ∀ j ∈ Ico (Meet.Weight.start D (F.size t)) (N s),
    ∀ x, ‖x‖ ≤ 1 → ∀ w, Ready α t j w →
      testNorm k 1 (Contact.probe b p₀ s j t x w - Contact.probe b p₀ s (j+1) t x w)
        ≤ exp (-(4*σ)*j) * b₀^(w.card+1) := by
  have hm := Nat.one_lt_cast.mp (F.period_gt.trans_eq hr.width_eq)
  obtain ⟨H,hH,c,hc₀,d₀,_,ho⟩ := Window.overflow hν hc hf hζ hr hs P
  obtain ⟨a,hM,d₁,hrd⟩ := Window.sensors hν hc hf hζ hm hr.index hs he
  obtain ⟨ξ,C,_,_,ha,_,_,_⟩ := hf
  have h₀ := Leaf.charge_pos hc₀
  have hB : 1 ≤ 2*b₁ := by linarith only [h₁]
  obtain ⟨H₀,hd,hrel,Z,hZ,hz,p,price,σ,hcap,hu⟩ := Window.choose hc hm ha h₀
    (bits β) mark k ρ a H (2*b₁)
  obtain ⟨d₂,hcontext⟩ := Window.resources (t := p) hp hc hK hi hfw hsh price
  obtain ⟨D₁,hD₁,hword⟩ := Window.collection hc hr hcons he hex hend ho h₁ hc₀ p
  obtain ⟨D₂,_,hgeom⟩ := hr.depth hc
  obtain ⟨D,hD,hv⟩ := Contact.enlarge (F := F)
    (hu.and (eventually_ge_atTop (max d₁ d₂))) (hD₁.trans (le_max_left D₁ D₂))
  refine ⟨D,hD₁.trans ((le_max_left ..).trans hD),p.decay/16,
    div_pos p.decay_pos (by norm_num),5*Assembly.base k H (2*b₁),Assembly.enough ..,?_⟩
  filter_upwards [hrd,hcontext,hword] with s hs' hct ht t ht' j hj x hx w hw
  obtain ⟨hl,hj'⟩ := mem_Ico.mp hj
  obtain ⟨⟨pay,hproj⟩,hmin⟩ := hv t j hl
  have h₁' := (Layer.later (F.size_nonneg t) ((le_max_left ..).trans hD)).trans hl
  have h₂' := (Layer.later (F.size_nonneg t) ((le_max_right ..).trans hD)).trans hl
  have hsch := (hgeom t (j+1) (h₂'.trans (Nat.le_succ _))).1.schedule
  have h := ht t ht' j (mem_Icc.mpr ⟨h₁',hj'.le⟩) x hx w hw
  have h' := ht t ht' (j+1) (mem_Icc.mpr ⟨h₁'.trans (Nat.le_succ _),hj'⟩)
    x hx w (Contact.ready_next hw)
  let base := hb s (-((j+1:ℕ):ℤ))
  obtain ⟨V,hV,W,hW,hQ,hdata⟩ := hs' j
    (mem_Ico.mpr ⟨(le_max_left ..).trans hmin,hj'⟩) base x
  obtain ⟨hav,htests⟩ := hct (j+1)
    (mem_Icc.mpr ⟨((le_max_right ..).trans hmin).trans (Nat.le_succ _),hj'⟩)
  have ctx := htests base x hx
  have stage := hav base x hx V hV W hW hQ
  exact Assembly.word (price := price) hr base (hb s (-(j:ℤ))) hsch hw h h' ctx pay ha
    (zero_le_one.trans hM) hH hB h₀ hZ hz hd hrel hcap hdata stage
    (hproj V _ stage ctx.stable)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
