module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Charge.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Charge.Plain

/-! After any stopping rule the full clock pays for close marks.
A separated sample uses only initial graph sums. At the shortest
step the ordinary pair estimate dispenses with auxiliary dipoles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Twist.Row.Retain.Calm (Indexed domain Comparable Paired Priced)
open Relative.Probe (frame)
open Bridge.Chain.Adaptive (padUnit)


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {a : Ω → S.I} {p : Ω → S.I → ℝ}
    {D : Finset Site} {m B ℓ v j : ℕ} {n ρ C e ε : ℝ} {H : (S.I → ℝ) → ℝ}
    {d : Ω → Site → ℝ} {f : Site → Site}

theorem Dominated.with_pads (h : Dominated S.graph S.q S.a μ a p)
    (hν : IsFreeBoundaryState betaChi ν) (hi : Indexed S) (hf : frame S.o v ⊆ domain S)
    (hc : Comparable ν S v) (hD : D ⊆ frame S.o v)
    (hq : 0 ≤ S.q) (hu : S.q ≤ 1) (hL : Local S.q D S.P (B*ℓ+2*ℓ) H)
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ D, 0 ≤ d ω x ∧ d ω x ≤ 1)
    (hw : ∀ᵐ ω ∂μ, ∑ x ∈ D, d ω x ≤ n)
    (hp : ∀ᵐ ω ∂μ, Pads ν S v j D (p ω) (d ω) f)
    (hB : 1 ≤ B) (hℓ : 1 ≤ ℓ) (hε : 0 < ε) (hn : 0 ≤ n)
    (hC : 0 < C) (he : 0 ≤ e)
    (ht : ∀ b ∈ S.panel v, Priced ν ρ (m+2) B C S v (S.panel v : Set S.I) b ℓ j e) :
    Paid μ (fun ω => Volume.future S.graph D S.P (a ω) (p ω) (d ω))
      (due m ε (row S D) (paidClock S D H) D.card
        (tupleFee ν ρ m ℓ j C e * Volume.fare S D S.q f S.a m (padUnit ν ρ j C) n)) := by
  apply h.future hq hu hL hd hB hℓ hε
  intro b hb
  have hb' : S.P b ∈ S.panel v := Arrival.mem_panel.mpr
    (by rw [hi.right (hf (hD hb))]; exact hD hb)
  have hr := h.fare hq (Long.Cone.Calm.padUnit_pos hν ρ j hC).le hn D f m
  refine (hr.scale (tupleFee_nonneg hν hC he ρ m ℓ j)).mono ?_ le_rfl
  filter_upwards [h.inside,hp,hd,hw] with ω ho hp' hd' hw'
  exact hp'.spaced hi hf hc hD hν ho.1 ho.2 hu hd' hw' hC he _ _ (ht _ hb')

theorem Dominated.without_pads (h : Dominated S.graph S.q S.a μ a p)
    (hν : IsFreeBoundaryState betaChi ν) (hi : Indexed S) (hf : frame S.o v ⊆ domain S)
    (hD : D ⊆ frame S.o v)
    (hq : 0 ≤ S.q) (hu : S.q ≤ 1) (hL : Local S.q D S.P (B*ℓ+2*ℓ) H)
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ D, 0 ≤ d ω x ∧ d ω x ≤ 1)
    (hw : ∀ᵐ ω ∂μ, ∑ x ∈ D, d ω x ≤ n)
    (hB : 1 ≤ B) (hℓ : 1 ≤ ℓ) (hε : 0 < ε) (hn : 0 ≤ n)
    (hC : 0 < C)
    (ht : ∀ b ∈ S.panel v, Paired ν (m+2) B C S (S.panel v : Set S.I) b ℓ 1) :
    Paid μ (fun ω => Volume.future S.graph D S.P (a ω) (p ω) (d ω))
      (due m ε (row S D) (paidClock S D H) D.card
        (terminalFee ν m ℓ C n * row S D)) := by
  apply h.future hq hu hL hd hB hℓ hε
  intro b hb
  have hb' : S.P b ∈ S.panel v := Arrival.mem_panel.mpr
    (by rw [hi.right (hf (hD hb))]; exact hD hb)
  have hr := Paid.sum D (fun x _ => h.leg hq (S.P x))
  refine (hr.scale (terminalFee_nonneg hν m ℓ hC.le hn)).mono ?_ le_rfl
  filter_upwards [h.inside, hd, hw] with ω ho hd' hw'
  exact plain_spaced hi hf hD hν ho.1 ho.2 hd' hw' hC _ _ (ht _ hb')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
