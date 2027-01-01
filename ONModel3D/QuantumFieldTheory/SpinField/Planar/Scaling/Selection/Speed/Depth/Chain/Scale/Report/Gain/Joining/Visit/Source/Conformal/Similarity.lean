module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Word

/-! The common stationary jet realizes all real translations and positive dilations of the separated magnetic kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}

open QFTInfra.Foundation (Point Config)
open Mark (moment)
open Short.Free (Fields)
open Letter.Period.Separated (Quotient project)

variable {n : ℕ} {ξ : Fin r → ℝ} (c : Fin n → Fin 2)
    {x : Config 2 n} (d : Fin n → Spacing)

set_option maxHeartbeats 550000
set_option maxRecDepth 4096

theorem standard_plain (hx : Function.Injective x) :
    y.standard (raw c x) ξ = y.kernel ξ n c x := by
  have he := y.standard_weighted c (fun _ => Frame.unit.2) (ξ := ξ) hx
  simp only [show Frame.unit.2.val = 1 from rfl,Real.one_rpow,Finset.prod_const_one,one_mul] at he
  exact he

open Short.Free (placed place_value functional_word)

variable {y}

theorem Tracks.similarity (h : y.Tracks ξ) (hx : Function.Injective x) (b : Point 2)
    {t : ℝ} (ht : 0 < t) :
    y.kernel ξ n c (fun i => t • x i + b) =
      t^(-(n:ℝ)*y.exponent ξ) * y.kernel ξ n c x := by
  let g : Sphere := (b,⟨t,ht⟩)
  let z := fun i => b + t • x i
  have hz : Function.Injective z :=
    fun _ _ he => hx ((smul_right_injective _ ht.ne') (add_left_cancel he))
  have hh : Mark.Interior (placed g (raw c x)) := ⟨fun _ => rfl,hz⟩
  have he := h _ _ hh (show Mark.Interior (raw c x) from ⟨fun _ => rfl,hx⟩)
    (fun M => by
      rw [Fields.jet,Fields.read,functional_word,functional_word]
      exact place_value a M (J := Letter.Period.Separated.Quotient a.drift M) _ _ _ _
        u.prepared.available (u.charge_mul M) (u.projected M) g _)
  have hu : placed g (raw c x) = weightedWord c z (fun _ => ⟨t,ht⟩) := by
    change weightedWord c z (fun _ => g.2 * Frame.unit.2) = _
    have he : g.2 * Frame.unit.2 = g.2 := Subtype.ext (mul_one _)
    rw [he]
  rw [hu,y.standard_weighted c _ hz,y.standard_plain c hx,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin] at he
  rw [show (fun i => t • x i + b) = z from funext fun i => add_comm _ _,
    neg_mul,mul_comm (n:ℝ),Real.rpow_neg ht.le,Real.rpow_mul_natCast ht.le,
    eq_inv_mul_iff_mul_eq₀ (pow_ne_zero n (Real.rpow_pos_of_pos ht _).ne')]
  exact he

theorem Tracks.translate (h : y.Tracks ξ) (hx : Function.Injective x) (b : Point 2) :
    y.kernel ξ n c (fun i => x i + b) = y.kernel ξ n c x := by
  simpa only [one_smul,Real.one_rpow,one_mul] using h.similarity c hx b one_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
