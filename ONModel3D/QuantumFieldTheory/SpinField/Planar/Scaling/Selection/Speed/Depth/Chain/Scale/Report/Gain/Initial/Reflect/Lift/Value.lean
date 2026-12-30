module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Reading

/-! A common terminal rule preserves coarse means pointwise in the true angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Lift

open MeasureTheory Finset Reference Carrier Readout
open Critical Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root.Block (width tile tile_disjoint)
open Recovery.Layer.Band.Tree (child child_mem combine one)
open Recovery.Letter (Word Sensor)
open Carrier.Spin (cellValue block)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {V W : Finset Site} {f g : (Site → A) → ℝ} {M ℓ ℓ' : ℕ}
    {P : Sensor A 0 ℓ} {Q : Sensor A 0 ℓ'} {ν : ProbabilityMeasure Ω}
    {p q : Letters A} {κ δ κ' δ' : ℝ} (T : Site → Word A M → Law A)

/-- Independence of the daughter blocks under the fine sensor. -/
private theorem product (P : Sensor A 0 ℓ) (σ : Ω) (y : ↥V → A) :
    let F := fun i : ↥V => fun w : Site → A => (T i.val (Spin.block M i.val w)).mass (y i)
    DependsOn (fun w => ∏ i, F i w) (region M V : Set Site) ∧
      (∫ w, ∏ i, F i w ∂(reader P).given σ) =
        ∏ i, ((Recovery.Layer.Band.Tree.one P M T).output.read σ i.val).mass (y i) := by
  intro F
  have hi (i : ↥V) (_ : i ∈ univ) :
      DependsOn (F i) (tile 0 M i.val : Set Site) := fun w v h =>
    congrArg (fun x => (T i.val x).mass (y i)) (funext fun d => h _ (child_mem M i.val d))
  have hz := Spin.zone_prod (reader P) σ univ (V := fun i : ↥V => tile 0 M i.val)
    (f := F) (fun _ _ _ _ h => tile_disjoint 0 M (fun e => h (Subtype.ext e))) hi
  refine ⟨hz.1.mono ?_,hz.2.trans (prod_congr rfl fun i _ =>
    (Spin.block_mean P T σ i.val (y i)).symm)⟩
  intro x hx
  obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i.val,i.property,hx⟩

/-- The coarse and fine realizations have the same mean at each
fixed spin configuration, including configurations in the free box. -/
theorem value (hf : Reads V f) (he : Q.read = (Recovery.Layer.Band.Tree.one P M T).output.read) :
    cellValue P (along T f) = cellValue Q f := by
  obtain ⟨g,_,hg⟩ := polynomial hf
  have h (w : Site → A) : along T f w =
      ∑ y, (∏ i : ↥V, (T i.val (Spin.block M i.val w)).mass (y i))*g y :=
    hg (rows T w) (exterior 0)
  funext σ
  change (∫ w, along T f w ∂(reader P).given σ) = ∫ y, f y ∂(reader Q).given σ
  simp_rw [h]
  rw [integral_finsetSum _ fun y _ =>
    (Spin.word_integrable (product T P σ y).1 _).mul_const _,hg]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_mul_const,(product T P σ y).2]
  change _ = (∏ i : ↥V, (Q.read σ i.val).mass (y i))*g y
  rw [he]

theorem expected (hf : Reads V f) (he : Q.read = (Recovery.Layer.Band.Tree.one P M T).output.read)
    (hp : Reported ν p P κ δ) (hq : Reported ν q Q κ' δ') :
    expect p (along T f) = expect q f := by
  rw [← (reads T hf).value_mean hp,← hf.value_mean hq,value T hf he]

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
