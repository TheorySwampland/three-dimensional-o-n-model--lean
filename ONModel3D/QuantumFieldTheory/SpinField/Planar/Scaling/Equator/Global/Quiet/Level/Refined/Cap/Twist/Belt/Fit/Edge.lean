module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Fit.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Level
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The four edge energies use the very same catalog. Bounding their signed half-sum gives a price independent of the number of individual atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Fit

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth fee Polynomial Affine)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open Refined.Surface (State)
open Cap.Window (Measurement Fixture ring)
open Cap.Passage (Stream)
open Cap.Local (ray ray_unit ray_spec)
open scoped InnerProductSpace ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z v : H} {X : ℕ → H} {G : Ground H} {B : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {M : Set ℂ → VonNeumannAlgebra H} {E T : Set ℂ}
    {s u a b d δ i o C t : ℝ} {c : ℂ} {D : ι → Set ℂ}
    {f g : Finset (Finset ι) → ℝ}

local notation "W" => placed (planeNet G.net) s
local notation "E₀" => ball c b
local notation "T₀" => ring c i o

open Refined.Congruence (Named Catalog Drawn Layers Lines)
open Refined.Boundary (paid Paid band_subset nearby factor)
open Refined.Valuation (Grid Strips)
open Refined.Refinement (gap_x gap_y gap_z)
variable {r : ℝ} {Y : H →L[ℂ] H} {L : Set (ℂ × ℝ)}
    {S X₀ X₁ : Finset (Finset ι)} {p : Grid (Finset ι)} {m : Strips (Finset ι)} {n : ℕ}

local notation "J" => index (envelope u) D
local notation "A" => 2*(amount C a+8)*r^31

open Refined.Congruence (straight straight_rule drawnAt original)

theorem drawn {p : ℂ} {r : ℝ} (hr : 0 < r) (hl : (p,r) ∈ L) :
    Drawn L 1 (ball p r) := by
  refine ⟨{(p,r)},by simp,fun j hj => (Finset.mem_singleton.mp hj).symm ▸ hl,?_⟩
  rw [frontier_ball p hr.ne']
  exact fun _ hz => mem_iUnion₂.mpr ⟨(p,r),Finset.mem_singleton_self _,hz⟩

namespace Program

variable (h : Program M Ω (3*16) C a) (hC : 0 ≤ C)
    (w : Measurement M (Y Ω) Ω u d E T D f) (h₀ : M T ≤ B)
    (h₁ : ∀ z ∈ closure T, ‖z‖ ≤ 3) (h₂ : ∀ z ∈ closure T, M (ball z (100*a)) ≤ B)
    (k : Catalog a 12 L) (hd : a ≤ d)
    (hr : 1 ≤ r) (hy : Y ∈ B.commutant) (hn : ‖Y‖ ≤ Real.exp r) (hx : ‖Y Ω‖ = 1)
include h hC w h₀ h₁ h₂ k hd hr hy hn hx

theorem read (hv : Drawn L 1 (envelope u)) (he : Drawn L 1 E)
    (ht : Named (envelope u) D L 2 (J T)) (hl : drawnAt straight d ⊆ L) :
    |Window.read u d E D f| ≤ 2 * factor (Plate.width (sheets u d D)) * A := by
  have hg : Lines (envelope u) D L 2 (sheets u d D) :=
    (straight_rule w.ratio).lines w.step (original w.ratio D d) w.radial hv hl
  have hh (S) (hs : S ∈ ({J E,(J E)ᶜ,∅,Finset.univ} : Finset (Finset (Finset ι)))) :=
    h.energy hC w h₀ h₁ h₂ k hd hr hy hn hx (Named.test w.chart.open_base w.disk hv he hs)
      ht w.far hg
  have hu := abs_le.mp (hh (J E) (by simp))
  have hv' := abs_le.mp (hh ((J E)ᶜ) (by simp))
  have hw := abs_le.mp (hh ∅ (by simp))
  have hz := abs_le.mp (hh Finset.univ (by simp))
  rw [Window.read,Valuation.edge_eq,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    div_le_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
  constructor <;> linarith only [hu,hv',hw,hz]

end Program

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Fit
end
