module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reservoir.Tail
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform small-window decay determines a common summable tail for an entire stream of inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Level.Read (SlitBound slit_prepared)
open Level.Read.Mix (gain direction norm_direction)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {X : ℕ → H} {P Q R B E L A : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {s t C u : ℝ}

variable [TopologicalSpace.SeparableSpace H]
    {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {N S T V : Set ℂ} {c p : ℂ} {b d r : ℝ}
local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

open Refined.Dyadic (step)
open Refined.Surface (State)
open Refined.Section (charge)
open Cap.Reservoir (Schedule Sample tail)
open Cap.Window (Atoms ring)
variable {E₀ : Set ℂ} {δ i o : ℝ} {d₀ : ℕ → ℝ}

def Uniform (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (X : ℕ → H) :=
  ∀ n : ℕ, ∀ R : ℝ, 12 ≤ R → ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ U A B, Dyadic.Small n s R U A B → ∀ j,
      |charge M (X j) Ω U A B| ≤ Dyadic.cost C γ s

theorem schedules (m : State G y s) (hr : Read.Dyadic.Regional G)
    (h : Stream B G.vacuum X x C) (ht : 0 < t) (hk : u ∈ Ioo (1:ℝ) 2)
    (ha : Select.Aligned u t E₀) (hb : Window.Room W T B)
    (hd : Uniform W G.vacuum X) :
    ∃ d, ∀ᶠ N in atTop, ∀ j, Schedule W (X j) G.vacuum u t E₀ T N d 1 := by
  obtain ⟨K,hK,he⟩ := ha
  obtain ⟨R,hR,h₁⟩ := Dyadic.bounded K
  obtain ⟨D,γ,hD,hγ,hh⟩ := hd (K.card+36) R hR
  have hu := (Dyadic.tends ht).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (((he.and (hu.eventually hh)).and (hu.eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)))).and (Reservoir.room hb ht))
  refine ⟨fun n => Dyadic.cost D γ (step t (n+1)),?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn j
  refine ⟨Dyadic.summable ht hγ D,?_,?_⟩
  · intro l hl p hp A B L hg
    exact (scaled m.net m.circles hr m.scale hg (div_pos (Dyadic.pos ht _) (by norm_num))
      (h.mono ((hN _ (hn.trans hl)).2 _ hp))).all j
  intro l hl
  obtain ⟨⟨⟨h₂,h₃⟩,h₄⟩,_⟩ := hN l (hn.trans hl)
  have hs := Dyadic.pos ht (l+1)
  have hi : step t l = 2*step t (l+1) := by rw [Dyadic.half]; ring
  rw [hi,one_mul]
  refine ⟨le_rfl,by linarith only [hs],by unfold Dyadic.cost; positivity,?_⟩
  exact fun _ _ _ hcut _ => h₃ _ _ _ (Dyadic.small hK hk h₂ hs (le_of_lt h₄) hR h₁ hcut) j

theorem tails (C t : ℝ) (d : ℕ → ℝ) :
    Tendsto (fun n => tail C t n d) atTop (𝓝 0) :=
  tendsto_sum_nat_add fun n => C * Boundary.multiplier 40 40 *
    (d n / min (step t n) (step t (n+1)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage
end
