module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Book.Measure
import Mathlib.Tactic.Ring

/-! The exact balance of a finite real valuation. Each conditional
charge is independent of the primitive chosen on that partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh

open Set Metric
open Refined.Cell (tile tile_mem code code_mem algebra Resolves Fine)
open Refined.Transverse (Circles)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {V E : Set ℂ} {r b q p u t c : ℝ} {N k n j : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}

open Twist.Fan (before after angle)
open Cap.Local (ray response)

local notation "V₀" => Exact.outer q u t
local notation "W₀" => Fan.window k (Exact.multiplier t)
variable {f : H → Finset (Finset ι) → ℝ}

def mass (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (V : Set ℂ) (b : ℝ)
    (D : ι → Set ℂ) (f : H → Finset (Finset ι) → ℝ) (x : H) (E : Set ℂ) :=
  ‖x‖^2 * Reading.onRegion M V D (ray Ω x) Ω (Cell.grid (tile V D) b) (f x) E

def charge (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (k : ℕ)
    (p q t : ℝ) (n j : ℕ) : H → ℝ :=
  let W := Fan.window k (Exact.multiplier t)
  node M Ω p q (angle k n j) (Fan.width k n) (W n j) (Fan.parent W n j)

local notation "F₀" => mass M Ω V₀ b D f
local notation "Q₀" => charge M Ω k p q t

variable [TopologicalSpace.SeparableSpace H]

theorem Row.charge (r : Row M Ω k N p q u t b D f) (s : Setting M k N p q u t c)
    (hx : Blend.Prepared (outside M u) Ω x) (hn : n ≤ N) (hj : j < count k n) :
    Q₀ n j x = Book.corner k p q W₀ (F₀ x) n j := by
  have h := r.table x hx
  obtain ⟨d,e⟩ := r.support n hn j hj
  have hp := Fan.panel s.strip s.positive s.small s.height hn hj
    (Exact.multiplier_range s.choice.index).1
  have hy := s.choice.charge s.strip s.positive s.small s.height hn hj h.chart h.tested
    h.positive r.mesh h.fine d e h.inside
  rw [Mesh.charge,value h.chart.net hp r.unit,hy]
  simp only [Book.corner,mass,mul_sub,mul_add]

theorem Row.balance (r : Row M Ω k N p q u t b D f) (s : Setting M k N p q u t c)
    (hx : Blend.Prepared (outside M u) Ω x) :
    F₀ x (ball 0 q) - F₀ x (ball 0 p) =
      Book.total k N (Book.step k N p q W₀ (F₀ x)) (fun n j => Q₀ n j x) :=
  (Book.measure s.positive N s.strip.order W₀ (F₀ x)).trans
    (Book.congr (fun _ _ => rfl) fun _ hn _ hj => (r.charge s hx hn hj).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh
end
