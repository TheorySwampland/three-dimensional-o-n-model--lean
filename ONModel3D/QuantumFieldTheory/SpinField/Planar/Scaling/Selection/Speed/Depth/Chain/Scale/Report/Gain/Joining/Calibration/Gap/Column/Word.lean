module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Factor

/-! Use the exact magnetic substitution inside a single inner
template. All the original scalar coefficients are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column

open Network Network.Flow Finset
open Slot (Mass Room point pairing)
open Letter.Period.Magnetic
open Initial.Place (Open reading)
open Initial.Window (shrink)
open Report (Step colors)
open Acceleration.Menu (Signal Fits wordGraph)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u Δ σ γ r : ℝ} {η : Wide} {m M j n k : ℕ}
    {p : Flow.Pattern} (h : Room F u η γ)
local notation "E" => Mass F u

theorem shrink_zero (x : E) : shrink h 0 x = x := by
  refine N.ext fun L => ?_
  have ht : Initial.Tested (fun x : E => N.eval _ x L) := ⟨L,fun _ => rfl⟩
  refine congrFun ((Initial.Window.shrink_tested h 0 L).ext_point η ht ?_) x
  intro w
  rw [Initial.Window.shrink_point]
  have hs : Slot.scale F 0 = ⟨1,one_pos⟩ :=
    Subtype.ext (by rw [Slot.scale_val,pow_zero,inv_one])
  have he : Initial.Window.reduced h 0 w = w := by
    apply Subtype.ext
    change Slot.shrinkBy (Slot.scale F 0) w.val = w.val
    rw [hs,Slot.shrinkBy]
    have hx : Item.scale (⟨1,one_pos⟩ : Critical.Spacing) = id :=
      funext (Network.Flow.scale_one one_pos)
    rw [hx,Function.id_comp]
  rw [he]

def spread (b : Fits F u r m j n p) (k : ℕ) :=
  Release.lower b.layout (fun _ => k) ((by norm_num : (0:ℝ) ≤ 1/3).trans h.lower) univ

theorem spread_scale (b : Fits F u r m j n p) (k : ℕ) (i : Fin p.size) :
    (spread h b k).scale i = Slot.scale F (n+k) := by
  change Release.size b.layout (fun _ => k) univ i = _
  rw [Release.size,ite_eq_left (mem_univ _)]
  apply Subtype.ext
  change (Slot.scale F n).val * (Slot.scale F k).val = (Slot.scale F (n+k)).val
  rw [Slot.scale_val,Slot.scale_val,Slot.scale_val,pow_add,mul_inv_rev,mul_comm]

variable (s : Signal A F u Δ σ) (S : Step F u Δ σ M A Θ)
    (hop : S.op = s.R) (hm : S.mark = s.mark) {v : Table.Map F.Tone} {U : A → Mass F u}
    {o : F.Tables} (hr : Release.Colors h o S v U)

include hop hm hr in
theorem word (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (b : Fits F u r m j n p) (hc : ∀ i, Open b.layout i) (hk : k ≠ 0)
    {O : Family} (hO : Mark.Book.Remote F O) :
    pairing h.fit.one h.upper η O o (F.slice o η.width)
      (wordGraph h p r m j n (Local.vector s j n k (v,U))) =
    pairing h.fit.one h.upper η O o (F.slice o η.width)
      ((spread h b k).product η h.fit.one h.upper
        (fun i => Array.mix U (s.scalar j n 0 k (p.color i)))) := by
  have he := Release.all h o 0 hO hi b.layout (fun _ => k)
    (Local.vector s j n k (v,U) ∘ p.color)
    (fun i => Array.mix U (s.scalar j n 0 k (p.color i)))
    ((by norm_num : (0:ℝ) ≤ 1/3).trans h.lower)
  rw [wordGraph,dite_eq_left b]
  simp only [reading,shrink_zero] at he
  refine he fun i => .inr ⟨hc i,?_⟩
  have hz (c : Fin 2) : Array.mix U (s.scalar j n 0 k c) =
      Signal.units F j n Δ • s.factor 0 k • colors S.mark U c := by
    rw [Report.colors_apply,hm,smul_sum,smul_sum]
    exact sum_congr rfl fun a _ => by rw [Signal.scalar,mul_smul,mul_smul]
  rw [Function.comp_apply,Local.combined _ _ _ _ S hop hm,hz]
  exact ((hr k hk _).smul _).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column
end
