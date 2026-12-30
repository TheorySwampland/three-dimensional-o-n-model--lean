module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Climb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Propagator

/-! At the reference law the two endpoint systems are precisely the
bordered systems of the magnetic and vacuum channels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space)
open Stress.Fusion.Odd
open Mobius.Table (Kit state)
open scoped Classical

namespace Realization

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {N : Tuning κ} {K : Kernel 2} {Δ q : ℝ}
    {k : Kit κ} {f : (κ → ℝ) →L[ℝ] Space (magneticExtension K) Δ}
    {g : Space (magneticExtension K) Δ →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    (h : Realization F N K Δ k f g D) (hd : D = Ring.inverse (g.comp f))
    {o : F.Tables}
    (hV : Steady F.cost F.period_pos o (reference K Δ k F.protect F.ratio.val))
    (hu : IsUnit (matrix (bounded ((F.pairing o).form (reference K Δ k F.protect F.ratio.val)))))

include h hd
local notation "V" => reference K Δ k F.protect F.ratio.val

/-- Invertibility of the system at the central point. -/
theorem point {e : (Fin 2 → ℝ) →L[ℝ] Space (magneticExtension K) Δ}
    (hh : Channel (F.ratio.val^Δ • radial K Δ F.ratio.val) f g D e q)
    (he : ∀ c, e (Pi.single c 1) = F.pointFactor N Δ • Magnet.state K Δ c)
    (hi : ∀ y : Fin 2 → ℝ, (∀ c, ∑ j, N.normal c j * g (e y) j = 0) → y = 0)
    (hn : bounded ((F.couples o F.long).form V) 1 ≠ 0)
    (hb : |(F.finer F.long).val| * ‖bounded ((F.gauge hV F.long hn).form V) ()‖ < 1) :
    IsUnit (border N.normal (bounded (Sum.elim
      ((F.propagator (F.rungs (F.dual hV hu) rfl) rfl (F.climb hV F.long hn hb) rfl).form V)
      ((F.fixed N (F.geometric (F.climb hV F.long hn hb) rfl) rfl).form V)))) := by
  refine hh.border_unit hi ?_ ?_
  · intro i j
    rw [bounded_finite,Sum.elim_inl]
    exact Frame.propagator_sum hh _ rfl _ rfl V (h.rungs hd hV hu)
      (Frame.climb_form h.fit h.sound h.geometry.pair hV h.paid.long hn hb) i j
  · intro i c
    rw [bounded_finite,Sum.elim_inr]
    have h₁ := h.paid.fixed_sum hV (F.geometric (F.climb hV F.long hn hb) rfl) rfl
      (F.ratio.val^Δ) (Frame.climb_geometric h.fit h.sound h.geometry.pair hV h.paid.long hn hb) i c
    refine h₁.unique ((hh.anchor_entry i c).congr_fun fun n => ?_)
    rw [he,h.point_read]

/-- Invertibility of the system at the vacuum. -/
theorem empty {e : (Fin 1 → ℝ) →L[ℝ] Space (magneticExtension K) Δ}
    (hh : Channel ((1:ℝ) • radial K Δ F.ratio.val) f g D e q)
    (he : ∀ c, e (Pi.single c 1) = state K Δ 1)
    (hi : ∀ y : Fin 1 → ℝ, (∀ _ : Fin 1, ∑ j, N.vacuum j * g (e y) j = 0) → y = 0) :
    IsUnit (border (fun _ : Fin 1 => N.vacuum) (bounded (Sum.elim
      ((F.propagator (F.rungs (F.dual hV hu) rfl) rfl (F.flat o) rfl).form V)
      ((F.hollowed o).form V)))) := by
  refine hh.border_unit hi ?_ ?_
  · intro i j
    rw [bounded_finite,Sum.elim_inl]
    refine Frame.propagator_sum hh _ rfl (F.flat o) rfl V (h.rungs hd hV hu) ?_ i j
    intro n
    rw [one_pow,mul_one]
    rfl
  · intro i c
    rw [bounded_finite,Sum.elim_inr]
    refine (h.paid.hollowed_sum hV i c).unique ((hh.anchor_entry i c).congr_fun fun n => ?_)
    rw [he,h.vacant_read,one_pow,one_mul]

end Realization

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
