module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Residue

/-! Read the actual motor density in a direction fixed by the
magnetic period. The conclusion is pointwise on every paid sphere. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period
open Flow.Room (SoundAt Terminal focus)
open Mark (Trace)
open Change (power array)
open scoped Matrix

private theorem held {ι J R : Type} [CommRing R] [CommRing J] [Algebra ℝ R]
    [Algebra ℝ J] [Fintype ι] [DecidableEq ι] (π : Reading R J)
    {A P W B : Matrix ι ι R} {ξ : ι → J} {l m k : ℕ}
    (hl : 0 < l) (hn : (A-1)^m = 0) (hP : A*P = 1)
    (hw : P^l * W = W * B^k) (hξ : applyTo π B *ᵥ ξ = ξ) :
    applyTo π A *ᵥ (applyTo π W *ᵥ ξ) = applyTo π W *ᵥ ξ :=
  carry_fixed (R := R) (J := J) (ι := ι) π (ξ := ξ) hl hn hP hw hξ

variable {κ τ J : Type} [CommRing J] [Algebra ℝ J]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {N : Tuning κ} {V : Family → ℝ}
    {s : F.Solvable τ N r o V} {S : (τ → ℝ) →L[ℝ] κ → ℝ}
    {u : Wide} {q : ℝ} (d : s.PeriodData)
    (h : Slot.Room F q u (F.ratio.val^3)) (p : Slot.Placement F q)
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient Z M) J) {ξ : Fin r → J}
    {W B : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    (H : Family → Sphere → J)

local notation "Y₀" => applyTo (R := Separated.Quotient Z M) (J := J) π W *ᵥ ξ

include d hx h₀ in
set_option maxHeartbeats 1200000 in
theorem motor (hS : s.spread = Frame.array S)
    (hm : Moved F ((Trace.jet Z M).diagram o u x)) {l : ℕ} (hl : 0 < l)
    (hw : ∃ A, array Z M (power s u ∘ x) * A = 1 ∧ A^l * W = W * B^F.long)
    (hξ : applyTo (R := Separated.Quotient Z M) (J := J) π B *ᵥ ξ = ξ)
    (hv : row (R := Separated.Quotient Z M) (J := J) π (Y₀) (localRead s h p S x Z M vacant) = 0)
    (ht : ∀ {a : Family × Sphere}, Terminal F F.bound a →
      H a.1 a.2 = row (R := Separated.Quotient Z M) (J := J) π (Y₀) (localRead s h p S x Z M (focus a.2 a.1)))
    (hc : Closes u x Z M π H (F.clamp s.twin rfl))
    (hr : Refines u x Z M π H N (F.climb s.steady N.finer s.fine s.fine'))
    {a : Family × Sphere} (ha : SoundAt F N F.bound a) :
    atPlace u x Z M π (Y₀) s.density a = H a.1 a.2 := by
  obtain ⟨A,hi,hw⟩ := hw
  have hT := held (R := Separated.Quotient Z M) (J := J) (ι := Fin r) π (ξ := ξ) hl
    (Change.power_nilpotent Z M d h₀) hi hw hξ
  have hb {b : Family × Sphere} (h' : Terminal F F.bound b) :
      atPlace u x Z M π (Y₀) (F.insert (F.charge s.column rfl) rfl) b = H b.1 b.2 :=
    (insertion Z M π d h p hx h₀ hS hm hT hv h').trans (ht h').symm
  exact refined (E₀ := F.insert (F.charge s.column rfl) rfl) (H := H) Z M π (Y₀) (F.clamp s.twin rfl) rfl hx h₀ rfl hb hc
    (F.climb s.steady N.finer s.fine s.fine') rfl hr ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
