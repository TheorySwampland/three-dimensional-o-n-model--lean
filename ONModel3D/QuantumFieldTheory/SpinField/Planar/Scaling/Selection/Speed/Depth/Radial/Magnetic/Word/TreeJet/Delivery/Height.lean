module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Experiment.Sheet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The smallness parameter for a chosen detector absorbs its own cutoff height. The terminal price only depends on the physical height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology
open Critical MeasureTheory NonGaussian Reference Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network
open Network.Flow.Mark (Book)
open Network.Eliminate (low)
open Magnetic.Word.Geometry (Allowed Ready)
open Layout (point)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {g m L N l n₀ k j s : ℕ}
    {κ : Type} {F : Flow.Frame κ} {book : Book κ} {t : F.Tone}
    {R ρ : Spacing} {T ε ξ ζ δ D D' C₁ r η B γ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) (A × Tag.Bits)} {P : Sensor (A × Tag.Bits) 0 L}
    {hν : IsFreeBoundaryState betaChi ν}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X} {x : X}
    {hb : Baseline U s (-(j:ℤ))}
    (h : Certificate hν K P g N j book t R ρ T l hb x k r δ ζ ε C₁ D' η B)

local notation "S" => box (Survey.extentBox m j)
local notation "Y" => Entry.thin m g j
local notation "Z" => Layout.sensor m N ρ j
local notation "m₀" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z
local notation "Q" => table hb S x
local notation "G" => value hν K P g N j book t R ρ T l
local notation "F₀" => fun a => Leaf.forecast K Y m₀ U s (-(j:ℤ)) x a k r C₁ δ
local notation "f₀" => fun u => adjust (Q) K Y Z F₀ G k r δ u (point book t j u)
local notation "g₀" => fun u => G u (point book t j u)
local notation "X₀" => fun u => output (Q) K Y Z F₀ G k r δ u (point book t j u)
local notation "p₀" => Profile.sample (fun i => Survey.panel K (Entry.thin m g i) m₀) U
local notation "p₁" => Contact.probe book p₀ s j t x

theorem lower_tolerance (hD : 1 ≤ D) (hD' : 1 ≤ D') (hγ : 0 < γ) :
    ∃ δ ∈ Set.Ioc (0:ℝ) (1/2), δ*(8*D'+1) ≤ γ*(8*D+1) := by
  have hp : 0 < 8*D'+1 := by positivity
  refine ⟨min (1/2) (γ*(8*D+1)/(8*D'+1)),⟨lt_min (by norm_num) (by positivity),
    min_le_left ..⟩,?_⟩
  exact (le_div_iff₀ hp).mp (min_le_right ..)

include h in
set_option maxHeartbeats 1300000 in
theorem Certificate.narrow_at (hh : HeightBound hν ρ D) (hd : 1 ≤ D)
    (hs : 64*ρ.val ≤ ε) (he : 0 ≤ η) (ht : δ*(8*D'+1) ≤ γ*(8*D+1)) (hg : γ ≤ 1/2) :
    Replace.Data h.context hν P T l g₀ D η ∧ Entry.Narrow f₀ g₀ D γ k r := by
  obtain ⟨hf,hg'⟩ := hh h hs he
  have hy (u : Cut.Atom (Contact.form t)) (hu : Allowed u) (o) :
      testNorm k r ((f₀) u o - C ((g₀) u o)) ≤ γ*(8*D+1) :=
    (h.small u hu o).trans ht
  refine ⟨hf,hd,?_,hg',hy⟩
  intro u hu o
  have hz : testNorm k r (C ((g₀) u o)) ≤ D := by
    rw [testNorm,radius_C,realNorm_eq]
    exact hg' u hu o
  have hx := map_add_le_add (testNorm k r) ((f₀) u o - C ((g₀) u o)) (C ((g₀) u o))
  rw [sub_add_cancel] at hx
  refine hx.trans ((add_le_add (hy u hu o) hz).trans ?_)
  linarith only [hd,hg,mul_le_mul_of_nonneg_right hg (zero_le_one.trans hd)]

variable [Fintype κ] [DecidableEq κ] {V H M d : ℝ} {n : ℕ}
    {a : Contact.Realization book t}

include h in
set_option maxHeartbeats 1300000 in
theorem Certificate.seal_at (hs : Small book t n j k H r M ε d a p₁)
    (hm : 2*M ≤ V) (hv : 5 ≤ V) (hb' : 1 ≤ B) (hc : B ≤ V) (he : 0 ≤ η) :
    Closure (Q) k r V η ε j t X₀ (Contact.fill book t p₁) := by
  refine hs.closure hm hv he ?_
  intro w hw
  exact (h.ordinary w hw).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hb') hc _) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
