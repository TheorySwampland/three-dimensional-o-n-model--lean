module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Only the original disk and chart enter the threshold and the exponential base. The cuts may be chosen after the threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt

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

open Refined.Congruence (Catalog straight list)
open Refined.Dyadic (step)
open Atlas (borders)
variable {P V R : ℝ} {K : Finset (ℂ × ℝ)}
variable [TopologicalSpace.SeparableSpace H]

theorem scale (m : State G y s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum u)
    (ht : t ∈ Ioo (1:ℝ) 2) (hTarget : Target W u c b) (ha : Select.Aligned u t E₀) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ᶠ n in atTop, Single G y s u c b (step t n) (P^n) := by
  obtain ⟨K,hK,hk⟩ := ha
  obtain ⟨r,_,hr'⟩ := Dyadic.bounded K
  let R := max 24 r
  have hR : 24 ≤ R := le_max_left ..
  have h₀ : ∀ j ∈ K, ‖j.1‖ ≤ R ∧ j.2 ≤ R :=
    fun j hj => ⟨(hr' j hj).1.trans (le_max_right ..),(hr' j hj).2.trans (le_max_right ..)⟩
  obtain ⟨V,hV,hl⟩ := Refinement.length_exists (Circles.ball c hTarget.positive)
  obtain ⟨C,hC,hg⟩ := Fit.price m hr (3*16)
  have hd := (Read.Dyadic.detects m.net m.circles hr).placed m.scale
  have hh := Atlas.compare m hΩ hd hTarget.ratio hK (by linarith only [hR] : 12 ≤ R) hl
  have hm := Atlas.choose hTarget.ratio hR h₀
  have hp := Cost.total_pos hV hC.le
  have ht' := zero_lt_one.trans ht.1
  have hs := Dyadic.tends ht'
  refine ⟨(1+Cost.total V C)*2^35,one_le_mul_of_one_le_of_one_le (by linarith only [hp])
    (one_le_pow₀ one_le_two),?_⟩
  filter_upwards [Congruence.spaced hk,hs.eventually hg,hs.eventually hh,hs.eventually hm,
    eventually_ge_atTop 1] with n hn hu hw ho' hn'
  exact single m hr hΩ hy ho hu hC.le hw hV (Dyadic.pos ht' n) (Cost.absorb hp ht.1.le hn') (ho' hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt
end
