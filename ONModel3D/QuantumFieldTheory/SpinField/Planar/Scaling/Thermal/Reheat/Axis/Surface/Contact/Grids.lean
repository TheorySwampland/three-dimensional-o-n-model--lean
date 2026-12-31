module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Estimates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Negative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the price of one rectangular probe before selecting a
mesh filter. The same constant therefore controls every moving
physical radius and every compact interval of translated times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Filter Set Real
open Equator.Loop.Time Equator.Arm.Slot.Step.Jump
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open scoped Topology

variable {b : ℕ → Length.Band} {t : ℕ → ℝ}

def Grids (b : ℕ → Length.Band) (t : ℕ → ℝ) : Prop :=
  ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
    ∃ (V : Ultrafilter Light.Index) (H : Type) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (_ : TopologicalSpace.SeparableSpace H)
      (G : Ground H), Nonempty (Geo b t U V G)

def Prices (b : ℕ → Length.Band) (t : ℕ → ℝ) : Prop :=
  ∃ K ≥ (0:ℝ), ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → Moving b t U K

theorem Grids.prices (g : Grids b t) (htw : Current.BoundedTwist)
    (hz : Tendsto (fun i => exp (t i) * Thermal.m (b i)) atTop (𝓝 0)) :
    Prices b t := by
  have hD := drift_input htw
  obtain ⟨_,_,p⟩ := hD.panels
  obtain ⟨Z,hZ,hz'⟩ := Rim.one_large hD.block hD.amplitude p
    (show (0:ℝ) < 1/16 by norm_num) (show (0:ℝ) < 1/256 by norm_num)
    (show (1:ℝ)/16 < 1/4 by norm_num) (show (1:ℝ)/256 < 1/4 by norm_num)
  obtain ⟨K,hK,hk⟩ := moving.{0} (p.strips b) hZ
  refine ⟨K,hK,fun U hu => ?_⟩
  obtain ⟨V,H,_,_,_,_,G,⟨q⟩⟩ := g U hu
  have a := q.estimates htw (hz.mono_left hu)
  apply hk (q.source a) _ a.price hu q.ht q.hV q.pairs q.he
  have hfee (r : ℝ) (hr : 0 < r) :
      Room.Fee b t U (r*(1/4)) (r*(1/4)) (r*(1/16)) (r*(1/256)) Z := by
    have h := (tendsto_exp_atTop.comp q.ht).atTop_mul_const hr
    filter_upwards [h.eventually hz'] with i hi
    simpa only [Function.comp_apply,mul_assoc] using hi (b i)
  intro s w hw
  have h₀ : 0 < w/4 := by positivity
  have h₁ : w/4 < w/2 := by linarith only [hw]
  apply Room.charge (w := w/16) (h := w/256) (a.price.shift s) q.hV (q.source a).unit
    (Lower.Scale.planar q.hm s) (Lower.Scale.rigid q.hr s)
    (Lower.Scale.circle ((q.source a).circles _ (exp_pos s))) (Lower.Scale.outer q.ho s)
    (q.pairs.shift s) (q.he.shift s)
    (by linarith only [hw]) (by linarith only [hw]) h₀ h₀ h₁ h₁
  have hh := Room.fee_shift (s := s) (r := w) (hfee _ (mul_pos (exp_pos s) hw))
  simpa only [div_eq_mul_inv,one_mul] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
