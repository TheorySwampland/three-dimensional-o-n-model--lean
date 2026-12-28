module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.System

/-! Construct the radial transport on any finer ultrafilter of the
lattice array. The exterior bound and local approximation need only be
proved on the original array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Family sample)
open Detection.Positive.Axial (shifted)
open Detection.Positive.Cross (Frame)
open Detection.Mixing (borel Priced Tested Projection)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {ι : Type*} {u : Ultrafilter ι} {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    {K : Family N Detection.Positive.Axial.width}
    {d b B y s : ℝ} {ξ : ℝ → P.E} {T : ℝ → P.E →L[ℝ] P.E}
open Detection.Mixing (spin Action PositivePlane Order SimpleBottom Observed averaged)
open Detection.Positive.Cross (wave inner_move)

variable {C : Frame P l} {χ : P.Charge} {v : P.E} {Q : ℝ × ℕ × ι → Wall.Pair}
    {U : P.E →L[ℝ] P.E}
open Detection.Mixing (Transport Doubling RegularHeat pull Advances Local distance factor factor_pos)
variable [CompleteSpace P.E] {S : Motion P} {J : ℕ} {ψ : P.Charge} {p r : ι → ℕ}

namespace System

variable {κ : Type*} {m : Filter κ} {f : κ → ι}

def transport [l.NeBot] (h : System C S N J B) (hn : Tendsto N l atTop)
    (hc : S.Charge χ ψ) (hs : 0 < s)
    (hr : Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 s)) (hf : Tendsto f m l) :
    Transport P χ m (r ∘ f) J where
  C _ := pull C hf
  T k := S.terminal (2^k*(factor J*s))
  contraction k := S.contraction (h.contraction hn)
    (mul_pos (by positivity) (mul_pos (factor_pos _) hs))
  injective := S.terminal_injective (mul_pos (by positivity) (mul_pos (factor_pos _) hs))
  commute := hc.commute (mul_pos (by positivity) (mul_pos (factor_pos _) hs))
  positive := h.positive.pullback hf
  eigen k e z hz := by
    have hh := (h.double.all (mul_pos (factor_pos _) hs) (plate_limit hr J) k e z hz).pullback hf
    simp only [pow_zero,one_mul]
    exact hh

theorem first [l.NeBot] {w : Ultrafilter κ} (h : System C S N J B)
    (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hh : RegularHeat P) (hc : S.Charge χ ψ) (hs : 0 < s)
    (hr : Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 s))
    (hr' : ∀ᶠ i in l, 2 ≤ r i) (hf : Tendsto f (w : Filter κ) l) :
    (h.transport hn hc hs hr hf).Initial B := by
  refine (h.transport hn hc hs hr hf).initial ht (hf.eventually hr') h.start h.price.le ?_
    ((h.pure _ hs r hr).pullback hh hn hf)
  have he := (h.exterior _ hs r hr _ (plate_limit hr J)).pullback hf
  simp only [transport,pow_zero,one_mul]
  exact he

end System

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
