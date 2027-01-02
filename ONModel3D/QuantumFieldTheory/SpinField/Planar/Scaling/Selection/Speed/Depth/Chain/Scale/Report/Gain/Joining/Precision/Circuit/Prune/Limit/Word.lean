module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Plain
import Mathlib.Tactic.Linarith

/-! Lift the observed magnetic insertions to the open diagram algebra. Keep the separation and support conditions on each individual word in its span. -/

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

def pieces (c : ℝ) (f : Leg → Prop) : Submodule ℝ (Mark.Space ℝ) :=
  Submodule.span ℝ {X | ∃ (n : ℕ) (w : Fin n → Leg), disjoint c w ∧
    (∀ i, f (w i)) ∧ (∏ i, token ℝ (w i)) = X}

theorem pieces_mono (h : ∀ v, f v → g v) : pieces c f ≤ pieces c g :=
  Submodule.span_mono (by
    rintro _ ⟨n,w,hw,hf,rfl⟩
    exact ⟨n,w,hw,fun i => h _ (hf i),rfl⟩)

theorem avoid_point (hx : X ∈ pieces c f) (p : Point 2) :
    ∀ᶠ y in 𝓝[≠] p, X ∈ pieces c (fun v => f v ∧ v.1 ≠ y) := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n,w,hw,hf,rfl⟩ := hz
    have hc (i : Fin n) : ∀ᶠ y in 𝓝[≠] p, (w i).1 ≠ y := by
      by_cases h : (w i).1 = p
      · rw [h]
        exact eventually_mem_nhdsWithin.mono fun _ hy => Ne.symm hy
      exact ((eventually_ne_nhds (Ne.symm h)).filter_mono nhdsWithin_le_nhds).mono
        fun _ he => Ne.symm he
    filter_upwards [eventually_all.mpr hc] with y hy
    exact Submodule.subset_span ⟨n,w,hw,fun i => ⟨hf i,hy i⟩,rfl⟩
  | zero => exact .of_forall fun _ => Submodule.zero_mem _
  | add z v _ _ hz hv =>
    filter_upwards [hz,hv] with _ h₁ h₂
    exact Submodule.add_mem _ h₁ h₂
  | smul r z _ hz =>
    filter_upwards [hz] with _ h₁
    exact Submodule.smul_mem _ r h₁

def multiplyLegs (a : Leg → Field 2 → ℝ) :
    Multiplicative (Multiset Leg) →* (Field 2 → ℝ) where
  toFun w := (w.toAdd.map a).prod
  map_one' := by
    change ((0 : Multiset Leg).map a).prod = 1
    rw [Multiset.map_zero,Multiset.prod_zero]
  map_mul' w v := by
    change ((w.toAdd + v.toAdd).map a).prod = (w.toAdd.map a).prod * (v.toAdd.map a).prod
    rw [Multiset.map_add,Multiset.prod_add]

def eval (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ c : ℝ) (n : ℕ) :
    Mark.Space ℝ →ₐ[ℝ] (Field 2 → ℝ) :=
  AddMonoidAlgebra.lift ℝ (Field 2 → ℝ) (Multiset Leg)
    (multiplyLegs fun v => narrow μ V δ ℓ c v n)

theorem eval_token (μ : FieldLaw 2) (V : Reader (A × Tag.Bits))
    (δ ℓ c : ℝ) (n : ℕ) (v : Leg) :
    eval μ V δ ℓ c n (token ℝ v) = narrow μ V δ ℓ c v n := by
  rw [eval,token,Depth.Radial.Magnetic.Word.Cut.Free.token,AddMonoidAlgebra.lift_single,one_smul]
  change (({v} : Multiset Leg).map (fun v => narrow μ V δ ℓ c v n)).prod = _
  rw [Multiset.map_singleton,Multiset.prod_singleton]

theorem eval_word (μ : FieldLaw 2) (V : Reader (A × Tag.Bits))
    (δ ℓ c : ℝ) (k : ℕ) (w : Fin n → Leg) :
    eval μ V δ ℓ c k (∏ i, token ℝ (w i)) = observed μ V δ ℓ c w k := by
  funext ω
  simp only [map_prod,eval_token,Finset.prod_apply,observed]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
