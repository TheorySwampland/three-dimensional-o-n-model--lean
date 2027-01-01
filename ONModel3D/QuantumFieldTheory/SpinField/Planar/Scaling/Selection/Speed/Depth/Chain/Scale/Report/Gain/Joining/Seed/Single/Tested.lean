module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Lower

/-! The lower physical comparison on a growing panel. Its width
and expense are shared with all the subsequent sweeps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout Rows Prices PricesAt Profile)
open Layer.Issue (source)
open Layer (Sensor Spot Pixel)
open NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open History (Disclosure)
open Passage.Cover (Canonical)
open Real (exp)
open Frontier.Letter.Physical (indexDecidable stopDecidable loss Tables)
attribute [local instance 2000] indexDecidable stopDecidable
variable {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m n k ℓ R R₁ v d t₀ r₀ : ℕ} {c χ κ η α δ β H z : ℝ}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)} {ρ : Tier.Route B (Word B m)}
    {s : List (History.Stage (Word B m × U))}
    {b : U → B} {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    {τ : Balance.Track B ρ J b G} {o : Shield.Lattice.Space} {Z : Finset Site}
    {L : Layout m} {σ : Sensor L} {p : PricesAt B m Z} {r : Rows L B}
    {hξ : IsFreeBoundaryState betaChi ξ} {y : Profile ξ ρ κ η k}

open Filter Critical
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)
open Joining.Experiment (Pixels)
open Joining.Experiment.Reading (InnerLimit)
open Frontier.Letter.Physical (frames shadows)
open Frontier.Letter.Physical.TreeLaw (Rules charts chartPrice topRule areas samples privateRows)
open Frontier.Letter.Physical.Window (region bridge chosen)
open scoped Topology

variable {T₀ : Tilt (Word B m)} {δ' D₀ t' : ℝ} {j N a : ℕ}
    {Q : FieldLaw 2} {U₀ : Reference.Sensor (Field 2) B}
    {g : Menu ξ m s.length η χ c}

open Translation.Placement
open Recovery.Letter.Restart.Symmetry (Group3)
open Joining.Experiment.Reading (Panel groupedReader)
open Frontier.Letter.Physical.Cut (cutoff)
variable {β₀ : Group3 →* Equiv.Perm B} {W : Reader B} {Δ : ℝ}
    {T : ℕ → Tilt (Word B m)} {S : ℕ → ℕ} {d₀ : ℕ × ℕ → ℕ}
    {outer₀ : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (S n) (T n).zone}
    {decoder : Decoder Index B} {σ₀ : SpinConfiguration 2}
    {h₀ : ∀ n, (T n).Disk δ' D₀} {ht : |t'| < δ'}
    {p₀ : ℕ × ℕ → Pixels B} {x₀ : ∀ j, Profile ξ ρ κ η (d₀ j)}
    {K : ℕ → Rules B m} {L₀ : ℕ} {κ₁ : ℝ}
local notation "F₀" => (atTop.curry atTop : Filter (ℕ × ℕ))

def Tested (g : Menu ξ m s.length η χ c)
    (ρ : Tier.Route B (Word B m))
    (outer₀ : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (S n) (T n).zone)
    (decoder : Decoder Index B) (h₀ : ∀ n, (T n).Disk δ' D₀) (ht : |t'| < δ')
    (d₀ : ℕ × ℕ → ℕ) (p₀ : ℕ × ℕ → Pixels B) : Prop :=
  ∀ z v, g.minimum ≤ v → ∀ᶠ n in atTop, ∀ a : ℕ,
    (3:ℝ)^((T n).zone ∪ box (S n)).card ≤ c * exp a →
    let j := 2*g.width*a+g.d
    ∀ᶠ l in atTop, lower (s := s) g ρ.kernel (h₀ n) ht (S n) n
      (Translation.Placement.finer Δ m (j+2) (outer₀ n) decoder) Q
      (d₀ (n,l)) j a v (Shield.Lattice.axis 1 z)
      (areas (fun l => p₀ (n,l)) (S n) (fun l => d₀ (n,l)) (T n) l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
