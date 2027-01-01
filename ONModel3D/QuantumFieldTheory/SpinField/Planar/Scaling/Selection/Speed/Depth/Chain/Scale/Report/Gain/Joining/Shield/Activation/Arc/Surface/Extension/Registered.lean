module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Approximation

/-! Bound each registered physical graph on the full complex disk. At every sampled real parameter the extension is its original reading at the chosen pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

open Network Network.Flow Network.Flow.Mark
open Scaling.Selection.Letter.Period.Magnetic.Print (change)

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {η : Wide} {Y : ℝ → Table.Map F.Tone} {D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ : ℝ → ℝ} {Δ : ℝ}

open Spherical Spherical.Mixed Spherical.Mixed.Terminal
open Scaling.Selection.Letter.Period.Magnetic.Print (Aligned)
open Critical (Spacing)

variable {b : Book κ} {C A : ℝ} {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ}
    {v w : Atlas.Space}

local notation "S" => Grade.Sample t b η C A Δ

open Spherical.Mixed.Pocket
open Spherical.Mixed.Magnetic (base mark mark_pos slope height scalar_le bound bound_one width)

local notation "K₀" => width F b
local notation "H₀" => bound F Δ
local notation "A₀" => mark t η
local notation "C₀" => base t η
local notation "P₀" => height (sheetBound t η (Y 0)) η
local notation "D₀" => slope F η

open Spherical.Projection.Registration (Model)

local notation "M₀" => allowance b (bound F Δ * base t η) (matrixBound (D 0))

variable {m : Model F}

def Admissible (t : Grade.Gain F o) (b : Book κ) (η : Wide)
    (y : Table.Map F.Tone) (d : (κ → ℝ) →L[ℝ] κ → ℝ) (Δ : ℝ) (m : Model F) :=
  itemBudget t b η y d Δ m.loss m.radius ≤ m.cost ∧
  mark t η ≤ m.mark ∧ η.val * surface (width F b) ≤ m.loss

namespace Input

variable (e : Input t η Y D δ Δ r)

def value (b : Book κ) (m : Model F) (g : Graph) :=
  g.value (Graph.chosen m.guard F.ratio.val g) b e.L e.V F

theorem read_graph (hf : Fit F) (p : S) (hp : Matches Y D δ x p)
    (hx : |x| < r) (v : Atlas.Space) (g : Graph) :
    read x (g.value v b e.L e.V F) = g.value v b p.L p.D F := by
  have h := Acceleration.Start.Stitch.graph_aligned b v
    (e.aligned hf p hp.1 hp.2.1 hx) F g e.V
  rw [e.change_eq p hp hx] at h
  exact h

theorem read_value (hf : Fit F) (p : S) (hp : Matches Y D δ x p)
    (hx : |x| < r) (m : Model F) (g : Graph) :
    read x (e.value b m g) = Mixed.Magnetic.globalAt p m g :=
  e.read_graph hf p hp hx _ _

theorem registered (hf : Fit F) (he : F.ends = b.ends) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : Grade.Sample t b η C A Δ, Matches Y D δ (u i) p)
    (hc : Admissible t b η (Y 0) (D 0) Δ m)
    {I : Type} {q : I → Atlas.Space} {d : Finset I} {g : Graph}
    (hz : z ∈ domain r) (hg : m.Valid q s d g)
    (hs : 0 < s) (hm : m.radius*s ≤ 1) (hs' : s ≤ 1) :
    ‖point z (e.value b m g)‖ ≤
      farCost (K₀) (P₀) (D₀) (Atlas.Gap.allowance*(s^3)⁻¹) * m.price s g := by
  have hd := e.cost hf he hu hp hz (Graph.chosen_norm m.guard F.ratio.val g)
  have ht := Mixed.Magnetic.paid (m := m) (M := (M₀)) (Δ := Δ) (b := b)
    (e.item_nonneg hd m) hc.1 hc.2.1 hc.2.2 g s
  exact (worldwide hg hs hm hs' m.loss_pos hd).trans
    (mul_le_mul_of_nonneg_left ht (mul_nonneg hd.pos (Real.exp_pos _).le))

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
