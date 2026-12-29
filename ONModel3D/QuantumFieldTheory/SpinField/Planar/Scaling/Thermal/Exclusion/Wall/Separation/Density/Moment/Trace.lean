module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Unit

/-! Read the mixed moments of individual exterior component products
against one radial vector. The same statement then holds for powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge.Outward

open Filter MeasureTheory Critical QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom reflected placed radial raw)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open Current.Lattice.Unique (Within outerSpace)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {x : Point 2} {r : Spacing}
    {O : Set (Point 2)} {a : Block}

open Recovery.Block (Inside)
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open Stress.Fixed (IsBoundedObservable)
open Separation.Window (normalized)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {h : Realizes ν S p u Q}
    {ι : Type} {l : Filter ι} {j : ι → ℕ} {Z : ι → Reading}
    {f : SpinTest 2} {n : ℕ}

variable {c : ℝ} {hm : HasProducts (rescale Q c)} {ξ : Stress.Shear.Positive.Magnetic K Δ}

def Represents (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (O : Set (Point 2)) (Z : ι → Reading) (x : Point 2) (r : Spacing)
    (c : ℝ) (hm : HasProducts (rescale Q c)) (ξ : Stress.Shear.Positive.Magnetic K Δ) : Prop :=
  ∀ a : Block, Within O a → ∃ b : Atom, Stress.Shear.Net.Window.raw hm a = reflected hm Δ x r b ∧
    Tendsto (mixed h j Z a) l (𝓝 ((c ^ a.n)⁻¹ * ⟪ξ,radial K Δ b.val⟫))

theorem Represents.component
    (ht : Represents h l j O Z x r c hm ξ)
    (hk : RepresentsCompactMoments (rescale Q c) K)
    (hl : ConformalLaw (rescale Q c) Δ)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ho : O ⊆ outside x r) (ha : Within O a) :
    Tendsto (mixed h j Z a) l (𝓝 ((c ^ a.n)⁻¹ *
      ⟪ξ,Current.Lattice.Unique.image K hm Δ x r (product hm Δ (ha.mono ho))⟫)) := by
  obtain ⟨b,he,hb⟩ := ht a ha
  rw [single hm hk hl hc (ha.mono ho) b he]
  exact hb

theorem Represents.limit
    (ht : Represents h l j O Z x r c hm ξ)
    (hk : RepresentsCompactMoments (rescale Q c) K)
    (hl : ConformalLaw (rescale Q c) Δ)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ho : O ⊆ outside x r) (hS : IsRawField S) (hz : ∀ w, IsBoundedObservable (Z w))
    (hf : Inside O f) (n : ℕ) :
    Tendsto (powers h j Z f n) l (𝓝 ((c ^ n)⁻¹ *
      ⟪ξ,Current.Lattice.Unique.image K hm Δ x r
        (power hm Δ (f := f) ⟨hf.1,hf.2.trans ho⟩ n)⟫)) := by
  rw [show powers h j Z f n =
    fun w => ∑ v : Fin n → Fin 2, mixed h j Z (leg f v) w from
      funext (powers_eq h hS hz j f n)]
  unfold Outward.power
  rw [map_sum,inner_sum,Finset.mul_sum]
  exact tendsto_finsetSum _ fun v _ => ht.component hk hl hc ho (leg_within hf v)

theorem Represents.polynomial
    (ht : Represents h l j O Z x r c hm ξ)
    (hp : 0 < c) (hk : RepresentsCompactMoments (rescale Q c) K)
    (hl : ConformalLaw (rescale Q c) Δ)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ho : O ⊆ outside x r) (hS : IsRawField S) (hz : ∀ w, IsBoundedObservable (Z w)) :
    PolynomialBound h l j O Z (1 + ‖ξ‖^2) := by
  intro k g hg b m ε he
  have hu (i) : Inside (outside x r) (g i) := ⟨(hg i).1,(hg i).2.trans ho⟩
  have hd := rescaled_bound hp hm hk hl hc ξ hu b m
  have hv := (tendsto_finsetSum Finset.univ fun i _ =>
    (ht.limit hk hl hc ho hS hz (hg i) (m i)).const_mul (b i)).pow 2
  exact (hv.eventually (gt_mem_nhds (hd.trans_lt (lt_add_of_pos_right _ he)))).mono
    fun _ hw => le_of_lt hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge.Outward
end
