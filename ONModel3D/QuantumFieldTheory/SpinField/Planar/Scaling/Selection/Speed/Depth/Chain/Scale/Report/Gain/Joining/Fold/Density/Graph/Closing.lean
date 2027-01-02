module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Uniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! A spatial sum on each ordinary record suffices for the derivative identity used by renewal. Every occurrence of the time response and of its drift multiplier uses the same data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Meet Selection.Path Selection.Path.Series Network
open Move Secant Critical WordJet PowerSeries
open Network.Flow.Mark (Book)
open Contact (Words)
open Magnetic.Word.Geometry (Ready)
open Density.Transfer (extent)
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
    {T : ℕ → List Signal.Mark → Profile.Panel A₀}
    {p : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {z : ℕ → Table.Map F.Tone} {N₀ : ℕ → ℕ} {C D : ℝ} {a : Arm.Rate}
    {price₀ : ℕ → F.Tone → ℝ}

local notation "P" => Magnetic.raw (Layer.chart F) z A N₀ p



local notation "p₀" => Profile.sample T U
local notation "p₁" => Contact.probe b p₀
local notation "graph" => Short.read b.unit b.base b.left b.right p₀

theorem together {a b c d M K : ℝ} (hu : |a-b| ≤ M)
    (hv : |b-c-d| ≤ K*M) : |a-c-d| ≤ (1+K)*M := by
  have h := (abs_add_le _ _).trans (add_le_add hu hv)
  rw [show a-b+(b-c-d) = a-c-d by abel] at h
  rwa [add_mul,one_mul]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6144 in
theorem Terminal.identity (h : Terminal l w N₀ U Y₀ T F b b₀)
    (hw : PositiveScale l w) (hF : 1 ≤ F.cost) (ha : Accurate l w F b p₀ ε)
    (hs : Arm.Stage l F A N₀ graph price₀ a C D)
    (hm : Layer.Matches l (Layer.chart F) A N₀ (Layer.weigh F u.val (Arm.layers graph)) p C)
    (hr : Meet.Weight.Room l w A N₀)
    (data : B.PeriodData) (hΦ : AnalyticAt ℝ Φ (F.slice o α.width))
    (hu : u.val < η.val)
    (hq : Stronger l w d (F.widen α.val u.val) (F.slice o α.width) (F.slice o u.width) P q)
    (he : ∀ k B₀ M E L : ℕ, ∀ᶠ D₀ in atTop, ∃ K ≥ (0:ℝ), ∀ᶠ s in l,
      let j := depth w D₀ s
      ∀ n : ℕ, extent b₀ j ≤ n → n ≤ extent L j →
      ∀ t, F.size t ≤ B₀*window w s → ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∃ g : Words t → Direction, (∀ u, Ready ε t j u →
        testNorm k 1 ((∑ c ∈ box n, source U Y₀ T b s j t x y c u) - g u) ≤ w s^E) ∧
      |(Layer.load F η.val t)⁻¹ * coeff k (differential b t (p₁ s j t x) g) -
        realResponse Φ q data.project V (Table.eval t) s k x y -
        productTerm H v s x k y t| ≤ K*w s^M) :
    ∀ n M B₀ : ℕ, ∃ K ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x y : X) t,
      F.size t ≤ B₀ * window w s →
      |(Layer.load F η.val t)⁻¹ *
          fderiv ℝ (fun a => coeff (n+1) (graph s (N₀ s) t a)) x y -
        realResponse Φ q data.project V (Table.eval t) s n x y -
        productTerm H v s x n y t| ≤ K * ‖w s^M * ‖x‖^n‖ * ‖y‖ := by
  refine uniform hs hm hr data hΦ hu hq ?_
  intro k M B₀
  obtain ⟨E,L,hW⟩ := h.replace hw hF ha k B₀ M
  obtain ⟨D₀,hd,K,hK,hg⟩ := (hW.and (he k B₀ M E L)).exists
  refine ⟨1+K,by positivity,?_⟩
  filter_upwards [hd,hg,hw.pos] with s h₁ h₂ h₃ x y hx hy t ht'
  obtain ⟨n,hn,hn',hh⟩ := h₁
  obtain ⟨g,hr,hh'⟩ := h₂ n hn hn' t ht' x y hx hy
  rw [Real.norm_of_nonneg (pow_nonneg h₃.le _)]
  exact together (hh t ht' x y hx hy g hr k le_rfl η.val η.nonneg) hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
