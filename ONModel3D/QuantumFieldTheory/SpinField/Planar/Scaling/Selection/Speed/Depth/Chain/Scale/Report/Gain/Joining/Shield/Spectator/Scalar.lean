module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Reach

/-! At the root the open branch gives one bounded multiplier in the original infinite-volume state for all exterior readings at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open scoped Topology Classical
open Network.Eliminate (low)
variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)
    (h : Fits R T A B x)

open QFTInfra.Foundation (Point)
open Stress (position)
open Network.Mobius.Table (position_sub)
variable {O : Set (Point 2)} {p : Option (Chain s)}

open Network.Diagram.Forest (children subtree length)
variable {i j : Branch s} {a : Option (Branch s)}

variable {I : Type} [Nonempty I] {v : I → Observable}
    (hv : ∀ t, IsBoundedObservable (v t))
    (hl : ∀ t, DependsOn (v t) (position (spacing T) ⁻¹' O))
    (g : Place R A B x p O) {K L D : ℝ}

variable (hb : ∀ t σ, |v t σ| ≤ 1)
    (hK : 1 ≤ K)
    (hleg : ∀ i : Leg s, Local ν (box (exitAt R T B x (.inl i)))
      (leg hν R T (x.1 i).2.1 (x.1 i).2.2).val K)
    (hwall : ∀ i : Chain s, ∀ j ≤ s.2.2 i, let r := B^j * entry R T B x (.inr i)
      Treated ν e (F r) (G r) L)
local notation "M" => fee A B x K (expense κ L)

include hK hleg hwall in
theorem scalar :
    ∃ Z : Observable, Measurable Z ∧ (∀ σ, |Z σ| ≤ K^endpoints s * expense κ L^marks s) ∧
      ∀ t, reading hν e F G h (install h g (v t) (hv t).1 (hb t) (hl t)) = ∫ σ, Z σ * v t σ ∂ν.toMeasure := by
  let X := fun t => rooted hν e F G h (install h g (v t) (hv t).1 (hb t) (hl t))
  have hb₀ := fold_load hν h hv hl g none (C := M)
    (f := fun j t => (X t j).val)
    (fun j _ => reach hν e F G h hv hl g hb hK hleg hwall j)
  have ho := hb₀.on trivial
  obtain ⟨Z,hm,hZ,he⟩ := ho.dual (fun _ => 1) 1 zero_le_one measurable_const (fun _ =>
    abs_one.le) (fun _ _ _ => rfl)
  rw [mul_one] at hZ
  change ∀ σ, |Z σ| ≤ ∏ i ∈ roots A B x, M i at hZ
  rw [fee_root h] at hZ
  refine ⟨Z,hm,hZ,fun t => ?_⟩
  rw [show (∫ σ, Z σ * v t σ ∂ν.toMeasure) = ∫ σ, v t σ * Z σ ∂ν.toMeasure from
    integral_congr_ae (.of_forall fun _ => mul_comm ..),← he t]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [foldAt,Pi.mul_apply,Finset.prod_apply,Function.comp_apply,atLayer,basePoint,
    Option.elim_none,sub_zero,mul_one]
  exact mul_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
