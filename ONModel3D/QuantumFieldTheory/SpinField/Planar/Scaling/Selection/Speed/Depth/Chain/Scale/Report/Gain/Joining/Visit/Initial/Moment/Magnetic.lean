module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Joint

/-! The physical compact moments determine every finite collection of initial readers at the moving law, with the original exterior block and scaling exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving

open MeasureTheory Network Network.Flow Finset Critical
open Flow.Slot (Local Mass)
open Reference (Reader)
open Stress.Shear.Net.Law (memLp_product memLp_power)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d : ℝ}
    {η : Wide} {g : Layout F u q} {μ : FieldLaw 2}
    {Y : A → Mass F u} {T : Reader A} {Z : Field 2 → ℝ}

open Initial.Window
open Stress.Multiple.Expansion.Window (Block)
open QFTInfra.Foundation (Point)
variable {n : ℕ} {K : Interaction.Kernel 2} {b : Block}
    {r : Fin n → Spacing} {z : Fin n → Point 2}
    {f : (Fin n → Mass F u) → ℝ}

theorem magnetic (hw : Admissible F η d) (hr : Realized g η d Y T μ)
    (hm : Bounded q μ) (hs : Mobius.Table.Symmetric K)
    (hp : RepresentsCompactMoments μ K) (hb : b.compact)
    (hf : Separate f) (h : OnPoints g η d r z b (Mobius.Table.value K) f)
    {v : Fin n → Field 2 → Field 2} (hv : ∀ i, View μ d (r i) (z i) (v i))
    (a : Fin n → A) :
    f (fun i => Y (a i)) =
      ∫ ω, (∏ i, (T.law (v i ω)).mass (a i)) * b.value ω ∂μ.toMeasure := by
  have hz : Moments μ b.value := Moments.prod _ (X := fun i ω => ω (b.tests i))
    (fun _ => memLp_power hm.products _)
  refine joint hw hr hm a (fun i => (hv i).preserves) hf hz (fun p => ?_)
  let w := fun i => (block (p i)).place d (r i) (z i)
  have hc (i) : (w i).compact := (compact (p i)).place d (r i) (z i)
  obtain ⟨hi,he⟩ := Window.moment hs hp (fused_compact hb hc)
  refine (recursive hw hf h (fun c x => by rw [map_smul,smul_eq_mul,mul_comm]) p).trans
    ((fold_eq b w _ hi).trans (he.trans ?_))
  exact integral_congr_ae (.of_forall fun ω =>
    (fused_value b w ω).trans (congrArg (· * b.value ω)
      (prod_congr rfl fun i _ => (hv i).value (p i) ω)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving
end
