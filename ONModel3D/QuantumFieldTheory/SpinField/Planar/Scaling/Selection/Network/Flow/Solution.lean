module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Equation

/-! Solve the reference equations using the vacuum, central magnetic point
and invariant energy-three channels. The identifying equations of the period
are retained. -/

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

variable {κ ι : Type} [Fintype κ] [Fintype ι] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {r : ℕ}
    {F : Frame κ} {N : Tuning κ} {K : Kernel 2} {Δ q q₁ q₂ : ℝ}
    {k : Kit κ} {f : (κ → ℝ) →L[ℝ] Space (magneticExtension K) Δ}
    {g : Space (magneticExtension K) Δ →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {o : F.Tables} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {t₀ : H →L[ℝ] H} {f₀ : (ι → ℝ) →L[ℝ] H} {g₀ : H →L[ℝ] ι → ℝ}
    {D₀ : (ι → ℝ) →L[ℝ] ι → ℝ} {e : (Fin r → ℝ) →L[ℝ] H}
    {e₁ : (Fin 1 → ℝ) →L[ℝ] Space (magneticExtension K) Δ}
    {e₂ : (Fin 2 → ℝ) →L[ℝ] Space (magneticExtension K) Δ}
    {P : (κ → ℝ) →L[ℝ] ι → ℝ} {S : (ι → ℝ) →L[ℝ] κ → ℝ} {J : (ι → ℝ) →L[ℝ] Fin r → ℝ}

local notation "V" => reference K Δ k F.protect F.ratio.val

theorem solvable (h : Realization F N K Δ k f g D)
    (hd : D = Ring.inverse (g.comp f)) (hi : IsUnit (g.comp f))
    (hV : Steady F.cost F.period_pos o V) (hΔ : Δ < 1) (hn : N.finer ≠ 0)
    (hp : Channel (F.ratio.val^Δ • radial K Δ F.ratio.val) f g D e₂ q₂)
    (hep : ∀ c, e₂ (Pi.single c 1) = F.pointFactor N Δ • Magnet.state K Δ c)
    (hip : ∀ y : Fin 2 → ℝ, (∀ c, ∑ j, N.normal c j * g (e₂ y) j = 0) → y = 0)
    (hv : Channel ((1:ℝ) • radial K Δ F.ratio.val) f g D e₁ q₁)
    (hev : ∀ c, e₁ (Pi.single c 1) = state K Δ 1)
    (hiv : ∀ y : Fin 1 → ℝ, (∀ _ : Fin 1, ∑ j, N.vacuum j * g (e₁ y) j = 0) → y = 0)
    (h₀ : ∀ n, Channel.coefficient t₀ f₀ g₀ D₀ n =
      P.comp ((Channel.coefficient (radial K Δ F.ratio.val) f g D n).comp S))
    (hc : Channel (F.ratio.val^3 • t₀) f₀ g₀ D₀ e q) (hJ : J.comp (g₀.comp e) = 1) :
    ∃ (s : F.Solvable ι N r o V) (d : s.PeriodData),
      s.fold = Frame.array P ∧ s.spread = Frame.array S ∧
        d.column = g₀.comp e ∧ d.project = J := by
  have hu : IsUnit (matrix (bounded ((F.pairing o).form V))) := by
    rw [h.pairing]
    exact hi
  obtain ⟨d,hb,hm,hr,hl⟩ := h.equation hd hV hu h₀ hc hJ
  have hlong := Frame.couples_ne h.fit h.sound h.geometry.pair h.paid.long o
  have hfine := Frame.couples_ne h.fit h.sound h.geometry.pair h.paid.fine o
  have hlong' := Frame.gauge_small h.fit h.sound h.geometry.pair hV hΔ F.long_pos h.paid.long hlong
  have hfine' := Frame.gauge_small h.fit h.sound h.geometry.pair hV hΔ hn h.paid.fine hfine
  let s : F.Solvable ι N r o V :=
    { steady := hV
      pairing := hu
      fold := Frame.array P
      spread := Frame.array S
      equation := d
      long := hlong
      long' := hlong'
      fine := hfine
      fine' := hfine'
      apart := Frame.couples_ne h.fit h.sound h.geometry.pair h.paid.apart o
      soft := Frame.couples_ne h.fit h.sound h.geometry.pair h.paid.soft o
      point := h.point hd hV hu hp hep hip hlong hlong'
      empty := h.empty hd hV hu hv hev hiv }
  let p : s.PeriodData := ⟨g₀.comp e,J,hJ,hb,hm,hr,hl⟩
  exact ⟨s,p,rfl,rfl,rfl,rfl⟩

end Realization

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
