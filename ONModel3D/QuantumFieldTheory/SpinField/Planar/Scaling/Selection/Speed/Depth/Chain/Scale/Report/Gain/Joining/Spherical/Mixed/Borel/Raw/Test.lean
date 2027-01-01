module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Operation

/-! A moving state can be tested by varying linear probes whose values on measurable magnetic monomials are measurable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw

open Network Network.Flow Network.Flow.Mark Spherical
open Speed.Depth.Radial.Magnetic.Word
open Spherical.Mixed (Graph)
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open scoped Classical

variable {X : Type} [MeasurableSpace X] {K : Kernel 2} {δ : ℝ}
    {α β : Type} {y : X → α → Leg}

abbrev Probe (X : Type) := X → Space ℝ →ₗ[ℝ] ℝ

def Test (Q : Probe X) : Prop :=
  ∀ {α : Type} (u : X → α → Leg), (∀ i, Measurable fun x => u x i) →
    ∀ t : Multiset α, Measurable fun x => Q x (t.map (token ℝ ∘ u x)).prod

def Moving (f : X → Space ℝ) : Prop :=
  ∀ Q : Probe X, Test Q → Measurable fun x => Q x (f x)

theorem source (hx : Spherical.Moment.Exchangeable K)
    (h : ∀ n l, ContinuousOn (K n l) {x | Function.Injective x})
    (hy : ∀ i, Measurable (fun x => y x i)) (d : β → ℝ) (P : Cut.Program α β) :
    Moving (fun x => Source.value (Grade.law K δ) (token ℝ ∘ y x) d P) := by
  intro Q hQ
  have hm (v : Cut.Slot α β) :
      Measurable (fun x => Source.slot (Grade.law K δ) (token ℝ ∘ y x) d v) := by
    cases v with
    | inl t =>
      simp_rw [Source.slot_open]
      exact moment hx h hy t
    | inr _ => exact measurable_const
  have hs (t : Multiset (Cut.Slot α β)) :
      Measurable (fun x => (t.map (Source.slot (Grade.law K δ) (token ℝ ∘ y x) d)).prod) := by
    induction t using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero,Multiset.prod_zero]
      exact measurable_const
    | cons i t ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons]
      exact (hm i).mul ih
  simp_rw [Source.expansion,map_sum,map_smul,smul_eq_mul]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.mul (hs (P.done i))).mul (hQ y hy (P.free i))

theorem ordered {s : Diagram.Shape} {κ : Type} [Fintype κ]
    (hx : Spherical.Moment.Exchangeable K)
    (h : ∀ n l, ContinuousOn (K n l) {x | Function.Injective x})
    (hy : ∀ i, Measurable (fun x => y x i)) (d : β → ℝ)
    (scheme : Cut.Scheme s α β κ) (A B : ℝ) {v : X → Diagram.Data s} (hv : Measurable v) :
    Moving (fun x => Source.value (Grade.law K δ) (token ℝ ∘ y x) d
      (scheme.program A B (v x))) := by
  intro Q hQ
  exact Mixed.Borel.by_order (T := Cut.Program α β) (A := A) (B := B)
    hv (scheme.program A B) (fun he => Mixed.Borel.invariant scheme he)
      (fun P x => Q x (Source.value (Grade.law K δ) (token ℝ ∘ y x) d P))
        (fun P => source hx h hy d P Q hQ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw
end
