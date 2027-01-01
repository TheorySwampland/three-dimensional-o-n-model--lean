module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sequential uniformity of the power bound gives a common exponent for the entire parameter interval. -/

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

def Uniform (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (Z : ℝ → H) (U : Set ℝ) : Prop :=
  ∀ f : ℕ → ℝ, (∀ i, f i ∈ U) → Passage.Uniform M Ω (Z ∘ f)

theorem Uniform.common (h : Uniform M Ω Z U) (n : ℕ) (hR : 12 ≤ R) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ N S L,
      Dyadic.Small n s R N S L → ∀ u ∈ U,
        |charge M (Z u) Ω N S L| ≤ Dyadic.cost C γ s := by
  by_contra hbad
  have aux (j : ℕ) : ∃ s ∈ Ioo (0:ℝ) (1/((j:ℝ)+1)), ∃ N S L, Dyadic.Small n s R N S L ∧
      ∃ u ∈ U, Dyadic.cost ((j:ℝ)+1) (1/((j:ℝ)+1)) s < |charge M (Z u) Ω N S L| := by
    by_contra! hh
    apply hbad
    refine ⟨j+1,1/((j:ℝ)+1),by positivity,by positivity,?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0:ℝ) < 1/((j:ℝ)+1))] with s hs
    exact hh s hs
  choose a ha N S L hg f hf he using aux
  obtain ⟨C,γ,hC,hγ,hh⟩ := h f hf n R hR
  have ht : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hv : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun j => (ha j).1.le) (fun j => (ha j).2.le) hl,
      Eventually.of_forall fun j => (ha j).1⟩
  obtain ⟨j,⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := ((((hv.eventually hh).and (ht.eventually_ge_atTop C)).and
    (hl.eventually_le_const hγ)).and
      ((hv.mono_right nhdsWithin_le_nhds).eventually_le_const zero_lt_one)).exists
  have hp := (ha j).1
  refine (he j).not_ge ((h₁ _ _ _ (hg j) j).trans ?_)
  unfold Dyadic.cost
  exact mul_le_mul_of_nonneg_right (mul_le_mul h₂
    (Real.rpow_le_rpow_of_exponent_ge hp h₄ h₃) (by positivity) (by positivity)) hp.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey
end
