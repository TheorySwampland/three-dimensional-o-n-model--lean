module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Closing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Result

/-! Only the middle part of each ordinary measurement remains in the graph differential. The same two exclusion scales apply to every inverse slot and every terminal box at the selected depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Meet Selection.Path Selection.Path.Series Network
open Move Secant Critical WordJet PowerSeries
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Lag.Puncture (Near Far)
open Lag.Puncture.Belt (middle)
open Lag (realResponse scalar_response raw_derivative)
open Network.Flow (Wide)
open scoped Topology

variable {ι κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {α u η γ : Wide} {l : Filter ℕ} {w A : ℕ → ℝ}
    {F : Flow.Frame κ} {r : ℕ} {N : Flow.Tuning κ} {o : F.Tables} {Y : Flow.Family → ℝ}
    {B : F.Solvable ι N r o Y} {d : ℕ → X}
    {Φ : Table.Map F.Tone → (Fin r → ℝ) →L[ℝ] Table.Map F.Tone}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}
    {V : Family ℕ X (Flow.Column X (ι → ℝ))}
    {H : Family ℕ X (X →L[ℝ] X →L[ℝ] Table.Map F.Tone)}
    [DecidableEq κ] {A₀ : Type} [Fintype A₀] {b : Book κ} {b₀ : ℕ} {ε : ℝ}
    {U : ℤ → Reference.Expansion ℕ A₀ X}
    {Y₀ : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A₀) → Direction}
    {m g n₀ b₁ : ℕ} {R ρ : Spacing}
    {K : Reference.Channel (width m) A₀} {Y₁ : ℕ → Signal.Mark → ℕ × Finset Site}
    {mark : Fin 2 → A₀ → ℝ}
    {p : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {z : ℕ → Table.Map F.Tone} {N₀ : ℕ → ℕ} {C D : ℝ} {a : Arm.Rate}
    {price₀ : ℕ → F.Tone → ℝ}

local notation "P" => Magnetic.raw (Layer.chart F) z A N₀ p
local notation "T" => fun j => Survey.panel K (Y₁ j) mark
local notation "p₀" => Profile.sample T U
local notation "p₁" => Contact.probe b p₀
local notation "graph" => Short.read b.unit b.base b.left b.right p₀

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6144 in
theorem Terminal.belt (h : Terminal l w N₀ U Y₀ T F b b₀)
    (hw : PositiveScale l w) (hF : 1 ≤ F.cost) (ha : Accurate l w F b p₀ ε)
    (hs : Arm.Stage l F A N₀ graph price₀ a C D)
    (hm : Layer.Matches l (Layer.chart F) A N₀ (Layer.weigh F u.val (Arm.layers graph)) p C)
    (hr : Meet.Weight.Room l w A N₀)
    (data : B.PeriodData) (hΦ : AnalyticAt ℝ Φ (F.slice o α.width))
    (hu : u.val < η.val)
    (hq : Stronger l w d (F.widen α.val u.val) (F.slice o α.width) (F.slice o u.width) P q)
    (hb₀ : Real.log F.period < b₀)
    (hgeom : TreeJet.Adjust.Geometry F b m g n₀ b₁ R ρ ε) (hi : Meet.Mixing.Interior K)
    (hnear : Near l w U Y₀ K Y₁ mark F b ε) (hfar : Far l w U Y₀ K Y₁ mark F b ε)
    (he : ∀ k B₀ M : ℕ, ∀ᶠ σ : ℝ in atTop, ∀ᶠ D₀ in atTop, ∃ Z ≥ (0:ℝ), ∀ᶠ s in l,
      let j := depth w D₀ s
      ∀ t, F.size t ≤ B₀*window w s → ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      |(Layer.load F η.val t)⁻¹ * coeff k (differential b t (p₁ s j t x)
          (middle w U Y₀ K Y₁ mark b σ s j t x y)) -
        realResponse Φ q data.project V (Table.eval t) s k x y -
        productTerm H v s x k y t| ≤ Z*w s^M) :
    ∀ n M B₀ : ℕ, ∃ K ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x y : X) t,
      F.size t ≤ B₀ * window w s →
      |(Layer.load F η.val t)⁻¹ *
          fderiv ℝ (fun a => coeff (n+1) (graph s (N₀ s) t a)) x y -
        realResponse Φ q data.project V (Table.eval t) s n x y -
        productTerm H v s x n y t| ≤ K * ‖w s^M * ‖x‖^n‖ * ‖y‖ := by
  refine h.identity hw hF ha hs hm hr data hΦ hu hq ?_
  intro k B₀ M E L
  obtain ⟨σ,hcut,htime⟩ :=
    ((Lag.Puncture.Belt.reduce hw hb₀ hgeom hi hnear hfar k B₀ L E).and (he k B₀ M)).exists
  filter_upwards [hcut,htime] with D₀ hcut' htime'
  obtain ⟨Z,hZ,hz⟩ := htime'
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hcut',hz] with s h₁ h₂ j n hn hn' t ht' x y hx hy
  exact ⟨middle w U Y₀ K Y₁ mark b σ s j t x y,h₁ n hn hn' t ht' x y hx hy,h₂ t ht' x y hx hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
