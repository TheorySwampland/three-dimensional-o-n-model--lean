module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Overlay

/-! Freeze the magnetic field and identify the corrected rows.
The full price does not see a corrected row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace TreeLaw

variable {η : Pattern 2 L.region}

open Critical
open Experiment.Reading (regroup)
open Physical.Window (region chosen)
open Recovery.Layer.Band.Tree (child)

variable (P₁ : Reference.Sensor (Field 2) B) (μ : ProbabilityMeasure (Field 2))
    (t : Balance.Track B ρ J b G) (K : Rules B m) (p : PricesAt B m Z)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)


def pricedRows (P₁ : Reference.Sensor (Field 2) B) (L : Experiment.Layout m)
    (H : Word B m → Law B) (K : Rules B m) (k : ℕ) (ω : Field 2) : Experiment.Rows L B where
  sensor z d _ := P₁.read ω (child m z.val d)
  measurable _ _ _ := measurable_const
  rule j z := mixed H K k (j+1,z)

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem priced_channel (H : Word B m → Law B) (ω : Field 2) :
    channel H (pricedRows P₁ L H K k ω) = fun z => mixed H K k z.val := by
  funext z
  rcases z with ⟨⟨_|i,v⟩,hz⟩
  · exact (ite_eq_left (Nat.zero_le _)).symm
  rfl

theorem priced_value (f : (L.Index → B) → ℝ) :
    value (L := L) (entries ((regroup P₁ m).draw μ) L.leaf)
      (fun z => mixed ρ.kernel K k z.val) f =
      ∫ ω, (((pricedRows P₁ L ρ.kernel K k ω).book t).law (Cut.neutral L)).mean (f ∘ extract b)
        ∂μ.toMeasure := by
  rw [sensor_value]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [project]
  simp_rw [prices,priced_channel]
  rfl

theorem early_mean (ω : Field 2) (f : L.State B U → ℝ) (hf : Ordered.Uses (earlier L k) f) :
    (((pricedRows P₁ L ρ.kernel K k ω).book t).law (Cut.neutral L)).mean f =
      (((fixedRows P₁ L ρ.kernel ω).book t).law (Cut.neutral L)).mean f := by
  refine Ordered.local_change (K := (pricedRows P₁ L ρ.kernel K k ω).book t)
    (J := (fixedRows P₁ L ρ.kernel ω).book t) (b := Cut.neutral L) (y := Cut.neutral L)
    (P := earlier L k) rfl (earlier_closed L k).book (earlier_closed L k).book ?_ hf
  rintro (i|⟨⟨_|j,z⟩,hz⟩) hi
  · rfl
  · rfl
  have hj : j+1+1 ≤ k+1 := (mem_filter.mp hi).2
  funext x
  change History.retarget t (mixed ρ.kernel K k (j+1,z)) (L.word b j x z) =
    History.retarget t ρ.kernel (L.word b j x z)
  simp only [mixed,ite_eq_left (by omega : j+1 ≤ k+1)]

def factor (P₁ : Reference.Sensor (Field 2) B) (H : Word B m → Law B)
    (p : PricesAt B m Z) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (z : ↥Z) (ω : Field 2) :=
  Cut.activity H (fixedRows P₁ L H ω) p (Cut.neutral L) hz z

include t in
theorem partition (hl : L.Separate) :
    value (L := L) (entries ((regroup P₁ m).draw μ) L.leaf)
      (fun z => mixed ρ.kernel K k z.val) (cost p hz) =
      ∫ ω, ∏ z, factor P₁ ρ.kernel p hz z ω ∂μ.toMeasure := by
  rw [priced_value P₁ μ t]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Function.comp_def,cost_eq]
  refine (early_mean (k := k) P₁ t K ω _ ?_).trans (Cut.bare_price hl t _ p _ hz)
  intro x y he
  refine prod_congr rfl fun z _ => congrArg (p.factor z) (funext fun d => congrArg b ?_)
  have hn := L.closed k z.val (hz z.val z.property) d
  rw [L.atom_eq x hn,L.atom_eq y hn]
  exact he _ (earlier_covers L k z.val d hn)

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
