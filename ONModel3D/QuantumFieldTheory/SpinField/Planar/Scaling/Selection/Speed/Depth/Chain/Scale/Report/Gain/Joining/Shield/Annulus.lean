module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Limit

/-! Allow the inner radius to reach two thirds of
the outer radius. This covers tests with a wider central block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield

open Finset MeasureTheory Reference StatisticalMechanics
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Tier (Route)
open Real (exp log)
open scoped Classical

variable {F C A Y Z : Type} {V U W I S : Finset Site} {i : Site}
    {m n N : ℕ} {d D κ : ℝ}


open Filter
open scoped Topology

variable [Fintype F] [Fintype C] [Nonempty F] [MeasurableSpace F] [MeasurableSpace C]
    {z : Letters (F × C)}

def Annulus (z : Letters (F × C)) (d D : ℝ) : Prop :=
  ∀ {V : Finset Site} {i : Site} {m n : ℕ}, 3*m ≤ 2*n → 4 ≤ n → Trace.window n i ⊆ V →
    Bound (entries z V) (Trace.window m i) (Trace.window n i) (D*(1+(n:ℝ))^3*exp (-(d*n)))

theorem Annulus.wall (h : Annulus z d D) : Wall z d D :=
  fun hm hn hi => h (by omega) hn hi

def Attained (z : Letters (F × C)) (d D : ℝ) : Prop :=
  ∀ {V : Finset Site} {i : Site} {m n : ℕ}, 3*m ≤ 2*n → 4 ≤ n → Trace.window n i ⊆ V →
    ∃ (ι : Type) (l : Filter ι) (p : ι → Trace.Pattern (F × C) V → ℝ),
      l.NeBot ∧ (∀ x, Tendsto (fun j => p j x) l (𝓝 (entries z V x))) ∧
      ∀ᶠ j in l, Bound (p j) (Trace.window m i) (Trace.window n i)
        (D*(1+(n:ℝ))^3*exp (-(d*n)))

theorem Attained.annulus (h : Attained z d D) (hz : Trace.Strict z) : Annulus z d D := by
  intro V i m n hm hn hi
  obtain ⟨ι,l,p,hl,hp,hb⟩ := h hm hn hi
  intro S A Y Z _ f a g ht
  exact le_of_tendsto
    (Trace.cost_limit (p := entries z V) (q := p)
      (fun x _ => hp x) (fun x _ => hz V x) f a g)
    (hb.mono fun j hj => hj S f a g ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield
end
