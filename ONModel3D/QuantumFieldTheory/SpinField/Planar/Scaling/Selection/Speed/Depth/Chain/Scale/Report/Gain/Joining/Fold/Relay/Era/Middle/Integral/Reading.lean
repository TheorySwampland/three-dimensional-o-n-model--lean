module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Width

/-! Integrate the physical reading on each occupied cell. Every choice of signed time can then be tested against the same value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Filter Network WordJet PowerSeries MeasureTheory
open QFTInfra.Foundation (Point)
open Lag.Puncture
open Lag.Puncture.Tile (tiles address Fits)
open Real (exp)
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {W G L r U δ : ℝ} {j k M : ℕ}
    {f : Site → Direction} {g : Point 2 → Direction} {z : Point 2}
    {T : Set (Point 2)} {S : Finset Site}
local notation "a₀" => Subtype.val (Signal.step F j)


def Sampled (F : Flow.Frame κ) (G L W r : ℝ) (j k M : ℕ)
    (z : Point 2) (T : Set (Point 2)) (S : Finset Site)
    (f : Site → Direction) (g : Point 2 → Direction) : Prop :=
  (∀ q ≤ k, IntegrableOn (fun x => coeff q (g x)) T) ∧
  ∀ x ∈ T ∪ tiles (Signal.step F j).val z S,
    let c := address (Signal.step F j).val z x
    Capped F G L W (r^(M+2)) j k (f c) ∧
    ∀ q ≤ k, |coeff q (PowerSeries.C ((F.period^j)^3) * f c) - coeff q (g x)| ≤ r^M

def measuredCell (F : Flow.Frame κ) (j : ℕ) (z : Point 2)
    (f : Site → Direction) (x : Point 2) : Direction :=
  PowerSeries.C ((F.period^j)^3)*f (address (Signal.step F j).val z x)

theorem sampled (hr : 0 ≤ r) (hu : ∀ x ∈ T, a₀*‖address a₀ z x‖ ≤ U)
    (h : ∀ x ∈ T ∪ tiles a₀ z S,
      Capped F G L W (r^(M+2)) j k (f (address a₀ z x))) :
    Sampled F G L W r j k M z T S f (measuredCell F j z f) := by
  refine ⟨fun q _ => ?_,fun x hx => ⟨h x hx,fun q _ => ?_⟩⟩
  · exact (Tile.integrable (Signal.step F j).property z _
      (fun i => coeff q (PowerSeries.C ((F.period^j)^3)*f i))).mono_set (cover hu)
  change |coeff q (measuredCell F j z f x) - coeff q (measuredCell F j z f x)| ≤ r^M
  rw [sub_self,abs_zero]
  exact pow_nonneg hr _

theorem Sampled.relax {N : ℕ} (h : Sampled F G L W r j k M z T S f g)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hN : N ≤ M) :
    Sampled F G L W r j k N z T S f g := by
  refine ⟨h.1,fun x hx => ?_⟩
  obtain ⟨hc,hg⟩ := h.2 x hx
  exact ⟨fun q hq => (hc q hq).trans (add_le_add
      (pow_le_pow_of_le_one hr.1 hr.2 (Nat.add_le_add_right hN 2)) le_rfl),
    fun q hq => (hg q hq).trans (pow_le_pow_of_le_one hr.1 hr.2 hN)⟩

theorem Sampled.compare (h : Sampled F G L W r j k M z T S f g)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hW : 1 ≤ W)
    (hfit : Fits a₀ z S T (r^M) (exp (widthPrice F G L * W)) δ) :
    testNorm k 1 ((∑ c ∈ S, f c) - integrate T g) ≤ ((k:ℝ)+1)*δ := by
  have h₀ : (a₀^3)⁻¹ = (F.period^j)^3 := by
    change (((F.period^j)⁻¹)^3)⁻¹ = _
    rw [inv_pow,inv_inv]
  refine estimate hfit h.1 ?_ (pow_nonneg hr.1 _)
  intro x hx q hq
  have he := (h.2 x hx).2 q hq
  have hu := (h.2 x hx).1 q hq
  rw [coeff_C_mul,← h₀] at he hu
  exact ⟨he,(add_le_add hu le_rfl).trans (width_bound hW hr F G L M)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
