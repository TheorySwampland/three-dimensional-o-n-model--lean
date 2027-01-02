module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Word
import Mathlib.Tactic.Linarith

/-! Every evaluated polynomial is bounded at fixed resolution. Its full magnetic information is contained in the union of its observation bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open Critical Reference MeasureTheory Filter Finset
open Network.Flow
open Network.Flow.Mark (Leg token)
open QFTInfra.Foundation (Point radius)
open Critical.Interaction (Kernel)
open Chain.Scale.Report.Gain.Joining
open Recovery.Letter
open Recovery.Strong.Magnetic (info info_mono)
open Letter.Packet.Field.Annulus (band)
open Spherical (Hall Data)
open scoped Topology Classical RealInnerProductSpace

variable {μ : FieldLaw 2} {δ c ℓ R : ℝ} {K : Kernel 2} {G : Reference.Source}
    {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)} {ψ : RealTest}
    {n : ℕ} {w : Fin n → Leg} {a : Spacing} {p : Point 2}
    {f g : Leg → Prop} {X Y : Mark.Space ℝ} {U : Set (Point 2)}
local notation "μ₀" => μ.toMeasure

theorem capped_add {U V : Field 2 → ℝ} (hu : Product.Capped μ.toMeasure U)
    (hv : Product.Capped μ.toMeasure V) : Product.Capped μ.toMeasure (U+V) := by
  obtain ⟨h₁,u,hu⟩ := hu
  obtain ⟨h₂,v,hv⟩ := hv
  refine ⟨h₁.add h₂,u+v,?_⟩
  filter_upwards [hu,hv] with ω hu hv
  exact (abs_add_le _ _).trans (add_le_add hu hv)

theorem capped_abs {U : Field 2 → ℝ} (hu : Product.Capped μ.toMeasure U) :
    Product.Capped μ.toMeasure (fun ω => |U ω|) := by
  obtain ⟨hm,u,hu⟩ := hu
  exact ⟨hm.abs,u,hu.mono fun _ h => (abs_abs _).trans_le h⟩

theorem eval_capped (μ : FieldLaw 2) (V : Reader (A × Tag.Bits))
    (δ ℓ c : ℝ) (k : ℕ) (X : Mark.Space ℝ) :
    Product.Capped μ.toMeasure (eval μ V δ ℓ c k X) := by
  induction X using AddMonoidAlgebra.induction_on with
  | of w =>
    change Product.Capped _ (eval μ V δ ℓ c k (AddMonoidAlgebra.single w 1))
    rw [eval,AddMonoidAlgebra.lift_single,one_smul]
    change Product.Capped _ ((w.map (fun v => narrow μ V δ ℓ c v k)).prod)
    induction w using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero,Multiset.prod_zero]
      exact ⟨measurable_const,1,.of_forall fun _ => by simp⟩
    | cons v w ih =>
      rw [Multiset.map_cons,Multiset.prod_cons]
      exact (reading_capped μ V δ ℓ c v k).mul ih
  | add _ _ h₁ h₂ => rw [map_add]; exact capped_add h₁ h₂
  | smul _ _ h₁ => rw [map_smul]; exact h₁.scale _

theorem eval_local (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ : ℝ)
    (k : ℕ) (hx : X ∈ pieces c f)
    (hu : ∀ v, f v → band v.1 (width c v) ⊆ U) :
    Measurable[info U] (eval μ V δ ℓ c k X) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨m,v,_,hf,rfl⟩ := h
    rw [eval_word]
    let _ : MeasurableSpace (Field 2) := info U
    exact measurable_fun_prod univ fun i _ =>
      (narrow_band μ V δ ℓ c (v i) k).mono (info_mono (hu _ (hf i))) le_rfl
  | zero => rw [map_zero]; exact measurable_const
  | add _ _ _ _ ih ih' => rw [map_add]; exact ih.add ih'
  | smul r _ _ ih => rw [map_smul]; exact measurable_const.mul ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
