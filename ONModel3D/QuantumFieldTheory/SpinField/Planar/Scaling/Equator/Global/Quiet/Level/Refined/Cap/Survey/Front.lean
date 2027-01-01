module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Head.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Head.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Head
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The three fixed exterior terms together satisfy the same continuation criterion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey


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

local notation "E₁" => ball c b
local notation "T₁" => ring c i o

open Refined.Dyadic (step)
open Refined.Section (charge)
open Refined.Boundary (multiplier multiplier_pos)
variable {N S L : Set ℂ} {p : ℂ} {A R r : ℝ} {n : ℕ} {Y : H →L[ℂ] H}
variable {U : Set ℝ} {Z : ℝ → H} {ε γ : ℝ}

variable {F : H → ℝ}

theorem steady (hf : Fast.Test B Ω F C n) (hp : ∀ z ∈ U, Fast.Ready B Ω (Z z) A)
    {z : ℝ} (hz : U ∈ 𝓝 z) : Fast.Local B Ω Z (fun p => F (Z p)) z := by
  let P := max 1 C
  have hP : 1 ≤ P := le_max_left _ _
  refine ⟨U,hz,A,hp,fun ε he => ⟨P,hP,n,?_⟩⟩
  filter_upwards [eventually_ge_atTop 1] with i hi
  refine ⟨F,⟨hf.affine,?_,hf.stable⟩,fun _ _ => by rw [sub_self,abs_zero]; exact pow_nonneg he.1.le _⟩
  intro r hr Y hy hn hx
  have hh : C ≤ P^i := le_trans (show C ≤ P from le_max_right _ _) (by simpa using pow_le_pow_right₀ hP hi)
  exact (hf.bound r hr Y hy hn hx).trans
    (mul_le_mul_of_nonneg_right hh (pow_nonneg (zero_le_one.trans hr) _))

variable [TopologicalSpace.SeparableSpace H]

theorem front (m : State G y s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum u)
    (j : Pair W u c b δ i o) (hi : W (envelope u) ≤ B) :
    ∃ C : ℝ, Fast.Test B G.vacuum (fun x => Window.front W x G.vacuum c b i o) C 31 := by
  obtain ⟨l,_⟩ := Local.ladder m j
  have h := Window.paid m hΩ hy ho j
  have w := UniqueCFT.Entropy.PulseWord.Algebra.vacuum hΩ
  have k := (Rail.rings m.net m.circles hr m.scale c i b o j.cuts.pos j.cuts.lower j.cuts.upper).1
  have hm := (m.net.placed m.scale).planar
  have hl := (hm.isotone j.room).trans hi
  have h₀ := hm.isotone (empty_subset (ball c i))
  obtain ⟨D,_,hd⟩ := Head.polynomial w l h k hl h₀
  refine ⟨D,Head.affine w l h hl h₀ (hm.locality (by simp))
    (hm.matrix _ isOpen_empty Bornology.isBounded_empty),hd,?_⟩
  intro x hx V C hv hp ht
  exact Passage.front m.net m.circles hr m.scale c j.cuts.pos j.cuts.lower j.cuts.upper hΩ
    ((stream hx hv hp ht).mono hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey
end
