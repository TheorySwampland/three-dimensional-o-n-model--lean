module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Algebra

/-! Uniform second moments pass from separated monomials to each finite magnetic polynomial. -/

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

open Meet.Marker (Second)

theorem Sample.word_bound (h : Sample μ V δ ℓ K ψ) (hc : 0 < c)
    (hw : disjoint c w) :
    ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop, Second μ₀ (observed μ V δ ℓ c w k) C := by
  obtain ⟨t,D,L,hs⟩ := h.prices
  have he : ∀ᶠ k in atTop, ∀ i, ready c (w i) k :=
    eventually_all.mpr (fun i => fine hc (w i))
  obtain ⟨M,hM⟩ := he.exists
  obtain ⟨B,hB,hb⟩ := moving_bound (ℓ := ℓ) hs hc hw hM univ
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop M] with k hk
  have heq : observed μ V δ ℓ c w k =
      moving (reading μ V δ ℓ c w M) univ (k-M) := by
    funext ω
    simp only [observed,moving,Meet.Marker.word,reading,Nat.add_sub_of_le hk]
  rw [heq]
  exact hb _

theorem Sample.polynomial_bound (h : Sample μ V δ ℓ K ψ)
    (hc : 0 < c) (hx : X ∈ pieces c f) :
    ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop, Second μ₀ (eval μ V δ ℓ c k X) C := by
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨_,v,hv,_,rfl⟩ := hm
    simp only [eval_word]
    exact h.word_bound hc hv
  | zero =>
    refine ⟨0,le_rfl,.of_forall fun k => ?_⟩
    rw [map_zero]
    exact ⟨MemLp.zero,by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨p,hp,hx⟩ := ih
    obtain ⟨q,hq,hy⟩ := jh
    refine ⟨p+q,add_nonneg hp hq,?_⟩
    filter_upwards [hx,hy] with k h₁ h₂
    rw [map_add]
    exact Meet.Calibration.add h₁ h₂ hp hq
  | smul r x _ ih =>
    obtain ⟨p,hp,hx⟩ := ih
    refine ⟨|r| * p,mul_nonneg (abs_nonneg _) hp,?_⟩
    filter_upwards [hx] with k h₁
    rw [map_smul]
    exact Meet.Calibration.multiply r h₁ hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
