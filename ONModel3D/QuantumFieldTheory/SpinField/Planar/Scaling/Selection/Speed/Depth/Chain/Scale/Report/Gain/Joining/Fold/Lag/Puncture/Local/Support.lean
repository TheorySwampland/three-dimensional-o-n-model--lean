module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.District
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Strip.Geometry

/-! The unconditioned mark is interior to either strip. Every untouched gate uses only exterior sites, independently of its forecast values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Critical Finset PowerSeries WordJet TreeJet Reference
open Fold.Density.Still (gate)
open Chain.Scale.Report.Gain.Carrier.Balance (atSite crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index shell district thickness)
open Condition (predicted others)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j s g : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {S : Finset Site} {c : Site}
    (Q : Model (↥S → A)) (U : ℤ → Reference.Expansion ℕ A X)
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
variable (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S) (mark : Fin 2 → A → ℝ) (x : X)

theorem site_local (s : ℕ) (i : Index p) (D : Set Site) (hi : (p.get i).1 ∈ D) :
    Local D (signal h mark U s j x i) := by
  intro y z he
  exact congrArg (original mark U s j x (p.get i)) (he _ hi)

theorem signal_local (s : ℕ) (i : Index p) (L : Strip H₀) :
    Local ↑(district m g H₀ (p.get i) L.inner) (signal h mark U s j x i) :=
  site_local U h mark x s i _ (Strip.position ..)

theorem centered_local (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : (↥(box (j^2)) → A) → Direction) (D : Set Site)
    (hd : (StatisticalMechanics.move c (box (j^2)) : Set Site) ⊆ D) :
    Local D (Relay.center Q (V ∘ crop hv)) := by
  intro y z he
  have eq : crop hv y = crop hv z := by
    funext i
    exact he (atSite hv i) (hd ((StatisticalMechanics.mem_move c i.val).mpr i.property))
  simp only [Relay.center,Function.comp_apply,eq]

theorem projected_local (f : Index p → (↥S → A) → Direction)
    (hr : Expense.Record K g j p) (i b : Index p) (hb : b ≠ i) (L : Strip H₀) :
    Local (district m g H₀ (p.get i) L.outer : Set Site)ᶜ (predicted Q (gate h) f b) := by
  intro y z he
  have hp : (gate h b).prob y = (gate h b).prob z := by
    funext o
    unfold gate Entry.sample
    refine congrArg (fun v => (Meet.Erase.rows K (Y₀ (p.get b)).2
      (Y₀ (p.get b)).1 v).mass o) ?_
    funext v
    exact he _ fun hv => disjoint_left.mp (gate_disjoint hr hb) v.property
      (Survey.district_mono m g H₀ (p.get i) L.right hv)
  simp only [predicted,report,hp]

theorem others_local (f : Index p → (↥S → A) → Direction)
    (hr : Expense.Record K g j p) (i : Index p) (L : Strip H₀) :
    Local (district m g H₀ (p.get i) L.outer : Set Site)ᶜ (others Q (gate h) f i) := by
  intro y z he
  rw [others,Finset.prod_apply,Finset.prod_apply]
  exact prod_congr rfl fun b hb =>
    projected_local Q h f hr i b (mem_erase.mp hb).1 L y z he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
