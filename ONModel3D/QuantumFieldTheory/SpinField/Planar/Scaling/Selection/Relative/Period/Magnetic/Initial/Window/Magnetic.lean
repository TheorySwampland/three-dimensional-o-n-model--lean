module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Recursive

/-! Simultaneous identification of the graph reading with actual
field probabilities against a fixed compact magnetic observer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window

open MeasureTheory Network Network.Flow Critical Finset
open Slot (Mass Local point)
open Mobius.Table (monic)
open Stress.Multiple.Expansion.Window (Block placeTest)
open Reference (Reader)
open Stress.Shear.Net.Window (mass)
open QFTInfra.Foundation (Config Point)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d : ℝ}
    {η : Wide} {g : Layout F u q} {n : ℕ} {μ : FieldLaw 2} {K : Interaction.Kernel 2}
    {r : Fin n → Spacing} {z : Fin n → Point 2} {b : Block}
    {f : (Fin n → Mass F u) → ℝ} {Y : A → Mass F u} {T : Reader A}

theorem moment (hs : Mobius.Table.Symmetric K) (hp : RepresentsCompactMoments μ K)
    (hb : b.compact) :
    Integrable (density b (Mobius.Table.value K)) ∧
      integrate b (Mobius.Table.value K) = ∫ ω, b.value ω ∂μ.toMeasure := by
  let D := fun x : Config 2 b.n => K b.n b.l x * mass b.f x
  have he : density b (Mobius.Table.value K) =ᵐ[volume] D := by
    filter_upwards [ae_injective_config b.n] with x hx
    rw [density,Mobius.Table.value_monic hs _ hx]
  obtain ⟨hi,hv⟩ := hp _ b.l b.f hb
  change Integrable D at hi
  exact ⟨hi.congr he.symm,(integral_congr_ae he).trans hv.symm⟩

structure View (μ : FieldLaw 2) (d : ℝ) (r : Spacing) (z : Point 2)
    (v : Field 2 → Field 2) : Prop where
  preserves : MeasurePreserving v μ.toMeasure μ.toMeasure
  places : ∀ (i : Fin 2) (f : RealTest) (ω : Field 2),
    v ω (componentTest i f) = ω (componentTest i (placeTest d r z f))

theorem View.value {r : Spacing} {z : Point 2} {v : Field 2 → Field 2}
    (h : View μ d r z v) (p : Polynomial q) (ω : Field 2) :
    ((block p).place d r z).value ω = p.value (v ω) := by
  exact prod_congr rfl fun i _ => (h.places (p.color i) (p.test (p.color i)) ω).symm

theorem magnetic (hw : Admissible F η d) (hr : Represents g η d Y T)
    (hm : FirstZero.RegularLaw μ) (hs : Mobius.Table.Symmetric K)
    (hp : RepresentsCompactMoments μ K) (hb : b.compact)
    (hf : Separate f) (h : OnPoints g η d r z b (Mobius.Table.value K) f)
    {v : Fin n → Field 2 → Field 2} (hv : ∀ i, View μ d (r i) (z i) (v i))
    (a : Fin n → A) :
    f (fun i => Y (a i)) =
      ∫ ω, (∏ i, (T.law (v i ω)).mass (a i)) * b.value ω ∂μ.toMeasure := by
  have hz : Moments μ b.value := Moments.prod _ (X := fun i ω => ω (b.tests i))
    (fun _ => Stress.Shear.Net.Law.memLp_power hm.products _)
  refine joint hw hr hm a (fun i => (hv i).preserves) hf hz (fun p => ?_)
  let w := fun i => (block (p i)).place d (r i) (z i)
  have hc (i) : (w i).compact := (compact (p i)).place d (r i) (z i)
  obtain ⟨hi,he⟩ := moment hs hp (fused_compact hb hc)
  refine (recursive hw hf h (fun c x => by rw [map_smul,smul_eq_mul,mul_comm]) p).trans
    ((fold_eq b w _ hi).trans (he.trans ?_))
  exact integral_congr_ae (.of_forall fun ω =>
    (fused_value b w ω).trans (congrArg (· * b.value ω)
      (prod_congr rfl fun i _ => (hv i).value (p i) ω)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window
end
